#!/bin/sh
set -eu
cd "$(dirname "$0")"

# A local toolchain is optional. Otherwise let elan use lean-toolchain.
if [ -x .lake/lean-4.37.0-darwin_aarch64/bin/lean ]; then
  PATH="$PWD/.lake/lean-4.37.0-darwin_aarch64/bin:$PATH"
fi
# Elan exposes lean and lake on PATH, but auxiliary checkers such as
# leanexport are shipped in the toolchain bin directory without proxies.
prefix=$(lean --print-prefix)
PATH="$prefix/bin:$PATH"
export PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
# The downstream section imports the later MSW classification. Use the
# MSW workspace to build both libraries with a single mathlib installation.
msw=../../msw-power-sums/lean
if [ ! -f "$msw/MSW.lean" ]; then msw=../research/msw/lean; fi
test -f "$msw/MSW.lean" || { echo "Missing the sibling MSW project" >&2; exit 1; }
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe)([^[:alnum:]_]|$)' \
    CKW.lean CKW/*.lean SectionEight.lean Check.lean CheckLocal.lean "$msw"/MSW.lean "$msw"/MSW/*.lean; then
  echo "Unexpected proof placeholder, axiom or unchecked implementation" >&2
  exit 1
fi
lean --version
(cd "$msw" && lake build CKW MSW)
LEAN_PATH=$(cd "$msw" && lake env printenv LEAN_PATH)
export LEAN_PATH
lean -DwarningAsError=true CheckLocal.lean
lean -DwarningAsError=true -o .lake/build/lib/lean/SectionEight.olean SectionEight.lean
lean -DwarningAsError=true Check.lean
leanchecker -v CKW
leanchecker -v SectionEight

if [ "${1:-}" = "--external" ]; then
  set -- CKW.ckw CKW.ckw_zeros CKW.theorem_1_2 CKW.equal_unit_indices \
    CKW.theorem_6_1 CKW.bound CKW.sharpness \
    CKW.Sharp.at_zero CKW.Sharp.at_positive CKW.normal \
    CKW.theorem_7_1 CKW.Profile.finite_test CKW.Profile.max_upper CKW.Profile.realize \
    CKW.profile_sharpness CKW.theorem_8_1 CKW.odd_classification \
    CKW.proposition_8_3 CKW.units_cyclotomic
  leanexport SectionEight -- "$@" > .lake/ckw.ndjson
  leanchecker-paranoid --from-export .lake/ckw.ndjson
  : > .lake/ckw.types
  nanoda_bin nanoda.json
  for name do
    # Polymorphic declarations have a universe suffix in Nanoda's output.
    grep -F -e "theorem $name " -e "theorem $name.{" .lake/ckw.types
  done
fi
