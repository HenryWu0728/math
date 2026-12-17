# Verification checkpoint, 2026-12-17

**Machine-checked scope.** [CKW.lean](CKW.lean) proves both forms of the original CKW conjecture and [Theorem 6.1](CKW.lean#L35-L47) on approximate zeros. The upper bound applies to all triples of distinct positive indices whose 3-adic valuations are not all equal. The proof imposes no coprimality or parity condition on that bound.

[Check.lean](Check.lean) redefines the valuation, spacing and minimum using only mathlib. It checks the upper bound and equality for every nonnegative spacing against these definitions. It also checks the following additional information about the [explicit families](CKW/Sharpness.lean).

* At spacing zero, the indices are $3,8,33$, the minimum is $5/3$ and $S_8=0$.
* At every positive spacing $s$, the indices are $1,6,3(2+3^s)$, the minimum is $1+s$ and $S_1=S_6=0$.
* Both constructions give units and satisfy the ordering, gcd, divisibility and spacing conditions.

## Environment

| Component | Version or revision |
| --- | --- |
| Lean on arm64 macOS | 4.37.0, `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| mathlib | v4.37.0, `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` |
| Lean export format | 3.1.0 |
| Nanoda | 0.4.31 |

## Checks

* Lake compiled all 45 CKW modules. The expanded specifications passed with warnings treated as errors. Each of the eight guarded declarations depends exactly on `propext`, `Classical.choice` and `Quot.sound`. No project proof uses a placeholder, a new axiom or a native decision oracle.
* `leanchecker -v CKW` replayed all 45 modules against their imports with the Lean kernel.
* `leanexport` exported the dependency closure of the eight declarations listed in [nanoda.json](nanoda.json). They comprise the two original equivalences, Theorem 6.1, its two parts, the two explicit families and the valuation normalization. `leanchecker-paranoid --from-export` accepted the export starting from an empty environment.
* Nanoda independently checked 61,586 declarations with no errors under the strict three-axiom allowlist. The [types printed by Nanoda](nanoda-types.txt) suppress proof bodies for readability. Both checkers received the full terms.
* These checks concern the formal statements and proofs. They do not establish priority or constitute a human referee report.

Run `sh verify.sh --external` to repeat the checks with the [pinned tools and dependencies](README.md#reproduce-the-checks). The [run log](verification.log) records a clean project build reusing the cached dependencies. The [checksums](SHA256SUMS) cover the inputs, documentation and recorded outputs.

The regenerated export had 443,188,790 bytes and SHA-256 `8eb8afc73da98aac417fa73f72bba08978d1974b302d1e6c518a5d41ade472cd` on this run. The digest identifies the file used in this check. Logical validation uses the statements and proof terms.
