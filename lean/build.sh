#!/bin/sh
# Builds a few modules at a time: the longest runs take 15 to 20 minutes and up to about 2 GB each.
set -e
lake build Search PrunedSearch Integ.Bridge Integ.Pruned
ls Run/*_*.lean | sed 's/\.lean$//; s#/#.#' | xargs -n 1 -P "${JOBS:-3}" lake build
lake build Final
cat > axioms_check.lean <<'X'
import Final.Sq9
import Final.Sq10
import Final.Sq11
import Final.Sq12
import Final.Tri10
import Final.Tri11
import Final.Tri12
import Final.Tri13
import Final.Tri14
#print axioms Integ.lower_bound
#print axioms Integ.square_11
#print axioms Integ.lower_boundP
#print axioms Integ.square_12
X
lake env lean axioms_check.lean
