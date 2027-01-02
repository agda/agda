Release notes for Agda version 2.10.0
=====================================

Highlights
----------

Installation
------------

* Agda supports GHC versions 9.2.8 to 9.14.2.

* New: GitHub releases include a statically linked Linux ARM64 binary
  (see [#7603](https://github.com/agda/agda/issues/7603)).

Pragmas and options
-------------------

Errors
------

Warnings
--------

* New warning `WrongAssociativity` suggests `infixr` for prefix operators
  declared with `infixl` and `infixl` for postfix operators declared with
  `infixr`.

* Warning `ShadowingInTelescope` is now on by default.

* `InstanceNoOutputTypeName` and `InstanceArgWithExplicitArg` now also warn
  about instance `variable` declarations and anonymous instance arguments
  in function types.

* New warning `PragmaCompileDefined` when a `COMPILE GHC` pragma overrides
  the definition of a (non-abstract) function.

* New warning `IncoherentInstanceOverlap` when an `INCOHERENT` pragma,
  import, open, or module application makes an `INCOHERENT` instance
  available that is equally specific as another active `INCOHERENT`
  instance ([#8958](https://github.com/agda/agda/issues/8958)).

Syntax
------

Changes to the Agda syntax.

Language
--------

Changes to type checker and other components defining the Agda language.

* The internal type checker now checks the cubical boundaries:
  the endpoints of path lambdas and path applications, and the side
  conditions of `primComp`, `primHComp`, `primTransp`, `primPOr`,
  `prim^glue` and `prim^glueU`
  (see [#8689](https://github.com/agda/agda/issues/8689)).
  Agda uses this checker for the types of with-functions, for
  `--double-check`, and in some other places, for example for
  `withReconstructed` in reflection.

  Thus Cubical Agda now rejects ill-typed with-abstractions that it
  accepted before, for example the `_UsingEq` idiom of the
  development version of the cubical library.

  Agda can now also reject some well-typed with-abstractions.
  The type of a with-function is normalised, so it can contain the
  side condition of a primitive that you did not write.  The
  conversion checker cannot always check such a side condition if its
  face contains an interval term that is neutral but not a variable,
  for example a postulate `i : I` or `h n` with `h : Nat → I`.

* The conversion checker now compares elements of a `Glue` type, or of
  an `hcomp` in the universe, on the face `φ` as well, not only their
  `unglue` images
  (see [#8974](https://github.com/agda/agda/issues/8974)).
  Without this check Agda accepted a proof of the empty type under
  `--cubical --safe`.

  If `φ` contains a neutral interval term that is not a variable,
  for example a postulate `i : I` or `h n` with `h : Nat → I`,
  Agda now compares such elements without η.

* `primFaceForall` now preserves inconsistent disjuncts such as `x ∧ ~ x`
  during reduction rather than discarding them
  (see [#9032](https://github.com/agda/agda/issues/9032)).
  Because `primFaceForall` returns an interval element rather than a face,
  discarding `x ∧ ~ x` made its reduction unstable under substitution and
  allowed deriving an inconsistency under `--safe --cubical=no-glue`.

Builtins
--------

* Binding the `BUILTIN REWRITE` relation will now reduce the name before binding it.
  This means you can now use an alias to another type as the rewrite relation
  (see https://github.com/agda/agda/issues/6697).

Reflection
----------

Library management
------------------

Interaction and emacs mode
--------------------------

* Bindings for all unicode mathematical font and other stylized variants of
  Latin letters, Greek letters, and digits, the superscript letters `𐞥ꟲꟳꟴ꟱𐞲ᶹ`,
  and the variant equality symbols `⧣﹦꞊`.

* The Emacs mode is now less eager to "pop up" the Agda information
  buffer.

  One can also choose between different policies, see the
  customisation option `agda2-information-window-policy`.

Backends
--------

Issues closed
-------------

For 2.10.0, the following issues were
[closed](https://github.com/agda/agda/issues?q=is%3Aissue+milestone%3A2.10.0+is%3Aclosed)
(see [bug tracker](https://github.com/agda/agda/issues)):

### Consistency issues

### Internal errors

### Other regressions

### Other issues

Pull requests merged for 2.10.0
-------------------------------
