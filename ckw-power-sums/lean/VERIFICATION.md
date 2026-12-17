# Verification checkpoint, 2026-12-17

**Machine-checked theorem.** The two statements in [CKW.lean](CKW.lean) formalize the original CKW equivalence and the common-zero criterion. [Check.lean](Check.lean) separately checks the statements after spelling out each power sum. It makes the expected axiom sets executable tests.

**Scope.** The local proof uses finite telescoping polynomials and the mixed case where at least one degree is a multiple of three and another is prime to three. The gcd and divisibility hypotheses imply precisely the conditions needed here. The formal proof covers all admissible degrees. The stronger estimates for approximate zeros and the constructions attaining them in the paper have no Lean claim in this package.

## Environment

| Component | Version or revision |
| --- | --- |
| Lean on arm64 macOS | 4.37.0, `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| mathlib | v4.37.0, `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` |
| Lean export format | 3.1.0 |
| Nanoda | 0.4.31 |

## Checks

* Lake compiled all 36 CKW modules. Both guards reported exactly `propext`, `Classical.choice`, `Quot.sound`. No CKW module contains a placeholder proof, an axiom declaration or a native decision oracle.
* `leanchecker -v CKW` replayed all 36 modules against their imports. This check uses the Lean kernel.
* The dependency closure of `CKW.ckw` and `CKW.ckw_zeros` was exported together. `leanchecker-paranoid --from-export` accepted it. The separate Nanoda type checker checked 61,238 declarations with no errors using the strict three-axiom allowlist in [nanoda.json](nanoda.json). See the [types printed by Nanoda](nanoda-types.txt). The underscores in that printout suppress proof bodies for readability. The verifier received the full terms.
* A supplemental attempt with the bundled `lean4lean` executable failed to read the Lean 4.37 object headers. It provided no verification result. The export-based checks avoid that binary interface.
* The verification is mechanical. No new human referee report or priority claim is implied.

Run `sh verify.sh --external` to repeat the checks. The [run log](verification.log) records a rebuild with no project build products present, reusing the pinned dependency checkouts and their cache. The [checksums](SHA256SUMS) cover the inputs, documentation and recorded outputs. The large export is regenerated locally.


Two builds produced byte-identical exports. The recorded export has 435,468,901 bytes and SHA-256 `6fa0322e498dd98aa17a53610b3932004fc8ce289c9c70704b9fa529236ce078`. This is a fingerprint of this run. Logical validation uses the theorem types and kernel checks.
