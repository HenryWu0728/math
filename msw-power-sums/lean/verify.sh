#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"

# Check every source module, including any files outside the main import chain.
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe)([^[:alnum:]_]|$)' MSW.lean MSW/*.lean Check.lean CheckCorollary63.lean; then
  echo "Unexpected proof placeholder, axiom or unchecked implementation" >&2
  exit 1
fi
lean --version
lake build MSW
lake env lean -DwarningAsError=true CheckCorollary63.lean
lake env lean -DwarningAsError=true Check.lean
lake env leanchecker -v MSW

if [ "${1:-}" = "--external" ]; then
  set -- MSW.conjecture12 MSW.classification MSW.theorem_1_2 MSW.sharpness \
    MSW.corollary_6_3 MSW.corollary_6_3_i MSW.corollary_6_3_ii MSW.no_distinct_tangent_lift \
    MSW.recovery MSW.theorem_7_1 MSW.theorem_7_2
  lake env leanexport MSW -- "$@" > .lake/msw.ndjson
  lake env leanchecker-paranoid --from-export .lake/msw.ndjson
  : > .lake/msw.types
  lake env nanoda_bin nanoda.json
  for name do
    grep -F "theorem $name " .lake/msw.types
  done
fi
