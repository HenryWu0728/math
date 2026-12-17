#!/bin/sh
set -eu
cd "$(dirname "$0")"

# A local toolchain is optional. Otherwise let elan use lean-toolchain.
if [ -x .lake/lean-4.37.0-darwin_aarch64/bin/lean ]; then
  PATH="$PWD/.lake/lean-4.37.0-darwin_aarch64/bin:$PATH"
  export PATH
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version
lake build CKW
lake env lean -DwarningAsError=true Check.lean
lake env leanchecker -v CKW

if [ "${1:-}" = "--external" ]; then
  set -- CKW.ckw CKW.ckw_zeros CKW.theorem_6_1 CKW.bound CKW.sharpness \
    CKW.Sharp.at_zero CKW.Sharp.at_positive CKW.normal
  lake env leanexport CKW -- "$@" > .lake/ckw.ndjson
  lake env leanchecker-paranoid --from-export .lake/ckw.ndjson
  : > .lake/ckw.types
  lake env nanoda_bin nanoda.json
  for name do
    grep -F "theorem $name " .lake/ckw.types
  done
fi
