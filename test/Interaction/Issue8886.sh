#!/usr/bin/env bash

AGDA=${1}

cd Issue8886 > /dev/null
rm -rf _build > /dev/null

# The first run writes the interface file and reports the warning.
${AGDA} --no-default-libraries Issue8886.agda

# The second run loads the interface file.
# The warning is turned off, so it must not be reported.
${AGDA} --no-default-libraries -WnoShadowingInTelescope Issue8886.agda

# The third run loads the interface file and reports the warning again.
${AGDA} --no-default-libraries Issue8886.agda

rm -rf _build > /dev/null
