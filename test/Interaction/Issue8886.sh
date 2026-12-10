#!/usr/bin/env bash

AGDA=${1}

cd Issue8886 > /dev/null
rm -rf _build > /dev/null

# The first run writes the interface file and reports the warning.
${AGDA} --no-default-libraries Issue8886.agda

# The second run finds the interface file, but rechecks the module,
# since the options changed.
# The warning is turned off, so it must not be reported.
${AGDA} --no-default-libraries -WnoShadowingInTelescope Issue8886.agda

# The third run rechecks the module, since the options changed,
# and reports the warning again.
${AGDA} --no-default-libraries Issue8886.agda

# The fourth run loads the interface file and accepts it.
# The warning is still on, so it is reported from the interface file.
${AGDA} --no-default-libraries Issue8886.agda

# The fifth run changes an unrelated warning, so the interface file is
# rejected.  The warning is reported by the recheck only, not a second
# time from the stale interface file.
${AGDA} --no-default-libraries -WnoEmptyPrivate Issue8886.agda

rm -rf _build > /dev/null
