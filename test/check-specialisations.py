#!/usr/bin/env python3

"""
Check a GHC build log for missed specialisation warnings that point to
top-level polymorphic Agda functions lacking an INLINE/INLINABLE pragma.

Usage:

    python3 test/check-specialisations.py <ghc-build-log>

The build should have been performed with ``-Wall-missed-specialisations
-Wwarn`` (and optimisation enabled).  Warnings about generated DFuns,
workers, or external library functions are intentionally ignored; only
source-level Agda functions from src/full are checked.
"""

import collections
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC_ROOT = os.path.join(ROOT, "src", "full", "Agda")

# Constraints hidden behind common type synonyms (e.g. Lens' TCState a).
HIDDEN_CONSTRAINT_RE = re.compile(
    r"\b(?:Lens'?|LensLike'?|Getter'?|Setter'?|Traversal'?|Fold'?|Prism'?|"
    r"Iso'?|Optional'?|Equality'?)\b"
)
def inline_pragma_re(name):
    return (
        r"\{-#\s*(?:INLINE|INLINABLE)\b[^#]*?"
        + re.escape(name)
        + r"(?![A-Za-z0-9_'])[^#]*#-\}"
    )


def noinline_pragma_re(name):
    return (
        r"\{-#\s*NOINLINE\b[^#]*?"
        + re.escape(name)
        + r"(?![A-Za-z0-9_'])[^#]*#-\}"
    )
ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")


def is_overloaded(signature):
    return "=>" in signature or bool(HIDDEN_CONSTRAINT_RE.search(signature))


def parse_source_definitions():
    """Return {unqualified_name: [definition, ...]} for src/full/Agda."""
    definitions = collections.defaultdict(list)

    for dirpath, _, filenames in os.walk(SRC_ROOT):
        for filename in sorted(filenames):
            if not filename.endswith(".hs") or filename.endswith(".hs-boot"):
                continue
            path = os.path.join(dirpath, filename)
            rel = os.path.relpath(path, os.path.join(ROOT, "src", "full"))
            module = rel[:-3].replace(os.sep, ".")
            with open(path, encoding="utf-8", errors="ignore") as handle:
                source_text = handle.read()
            lines = source_text.splitlines()

            for index, line in enumerate(lines):
                match = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*::", line)
                if not match:
                    continue
                name = match.group(1)
                signature_lines = [line]
                end = index + 1
                while end < len(lines) and (
                    lines[end].startswith(" ") or lines[end].startswith("\t")
                ):
                    signature_lines.append(lines[end])
                    end += 1
                signature = " ".join(part.strip() for part in signature_lines)
                if not is_overloaded(signature):
                    continue

                # Pragmas may occur before the signature or after the binding
                # (including on the same line as the binding).
                has_inline = bool(
                    re.search(inline_pragma_re(name), source_text)
                )
                has_noinline = bool(
                    re.search(noinline_pragma_re(name), source_text)
                )

                definitions[name].append(
                    {
                        "module": module,
                        "file": rel,
                        "line": index + 1,
                        "signature": signature,
                        "has_inline": has_inline,
                        "has_noinline": has_noinline,
                    }
                )

    return definitions


def warning_function_name(line):
    if "Could not specialise imported function ‘" in line:
        return line.split("‘", 1)[1].rsplit("’", 1)[0]
    if "Could not specialise imported function `" in line:
        return line.split("`", 1)[1].rsplit("'", 1)[0]
    return None


def definitions_for_warning(name, definitions):
    # Ignore generated bindings: DFuns ($f...), workers ($w...),
    # specialisations ($s...), class methods ($c...), etc.
    if "$" in name or ":" in name:
        return []
    last = name.split(".")[-1]
    candidates = definitions.get(last, [])
    if name.startswith("Agda."):
        module, _ = name.rsplit(".", 1)
        exact = [d for d in candidates if d["module"] == module]
        if exact:
            return exact
    # Unqualified names and module aliases (e.g. SynEq.foo) are matched
    # by their unqualified function name.
    return candidates


def main(argv):
    if len(argv) != 2:
        print(f"Usage: {argv[0]} <ghc-build-log>", file=sys.stderr)
        return 2

    log_path = argv[1]
    try:
        with open(log_path, encoding="utf-8", errors="ignore") as handle:
            log = handle.read()
    except OSError as error:
        print(f"Could not read build log {log_path}: {error}", file=sys.stderr)
        return 1

    log = ANSI_RE.sub("", log)
    definitions = parse_source_definitions()

    warnings = 0
    missing = collections.OrderedDict()  # (module, name, line) -> details
    for line in log.splitlines():
        name = warning_function_name(line)
        if name is None:
            continue
        warnings += 1
        for definition in definitions_for_warning(name, definitions):
            if definition["has_inline"] or definition["has_noinline"]:
                continue
            key = (definition["module"], name.split(".")[-1], definition["line"])
            if key not in missing:
                missing[key] = definition

    if not missing:
        print(
            f"✅ No missing specialisation pragmas found "
            f"(checked {warnings} missed-specialisation warnings)."
        )
        return 0

    print("❌ Missing INLINE/INLINABLE pragmas on polymorphic Agda functions:")
    print()
    for (module, name, _), definition in missing.items():
        print(
            f"  {module}.{name} "
            f"(src/full/{definition['file']}:{definition['line']})"
        )
        print(f"    {definition['signature']}")
        print(f"    Fix: add {{-# INLINABLE {name} #-}} (or a suitable SPECIALISE pragma).")
        print()
    print(
        f"Found {len(missing)} source function(s) without specialisation pragmas "
        f"among {warnings} warnings."
    )
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
