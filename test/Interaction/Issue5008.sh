#!/bin/sh

AGDA=$1
file="Issue5008.agda"

$AGDA -v0 --interaction-json --color=never <<EOF
IOTCM "$file" None Indirect (Cmd_load "$file" [])
IOTCM "$file" None Indirect (Cmd_give WithoutForce 0 noRange "\n  ?")
IOTCM "$file" None Indirect (Cmd_refine_or_intro False 1 noRange "   ?")
EOF
