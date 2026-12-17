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
  lake env leanexport CKW -- CKW.ckw CKW.ckw_zeros > .lake/ckw.ndjson
  lake env leanchecker-paranoid --from-export .lake/ckw.ndjson
  : > .lake/ckw.types
  lake env nanoda_bin nanoda.json
  grep '^theorem CKW.ckw :' .lake/ckw.types
  grep '^theorem CKW.ckw_zeros :' .lake/ckw.types
fi

