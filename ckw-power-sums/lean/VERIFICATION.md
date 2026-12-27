# Verification checkpoint, 2026-12-27

**Machine-checked scope.** [CKW.lean](CKW.lean) proves both forms of the original CKW conjecture, [Theorem 6.1](CKW.lean#L36-L48) on approximate zeros and [Theorem 7.1](CKW.lean#L52) on the exact optimum for distinct degree valuations. The upper bound applies to all triples of distinct positive indices whose 3-adic valuations are not all equal. The proof imposes no coprimality or parity condition on that bound.

[Check.lean](Check.lean) redefines the valuation, spacing and minimum using only mathlib. It checks the upper bound and equality for every nonnegative spacing against these definitions. It also checks the following additional information about the [explicit families](CKW/Sharpness.lean).

* At spacing zero, the indices are $3,8,33$, the minimum is $5/3$ and $S_8=0$.
* At every positive spacing $s$, the indices are $1,6,3(2+3^s)$, the minimum is $1+s$ and $S_1=S_6=0$.
* Both constructions give units and satisfy the ordering, gcd, divisibility and spacing conditions.

For Theorem 7.1, [ProfileMax](CKW/ProfileMax.lean) gives an attained supremum and identifies it with a finite maximum. [ProfileEntry](CKW/ProfileEntry.lean) checks the two possible nonzero ternary digits at each index, and [ProfileFamily](CKW/ProfileFamily.lean) supplies the equality construction. The tests check the gap parameters, gcd, divisibility and the minimum $10/9$ at $1,72,75$.

[SectionEight](SectionEight.lean) proves Theorem 8.1 and Proposition 8.3 as stated, using the later MSW classification. The stronger results are also checked. The three boundary classes suffice for all odd triples in Theorem 8.1, and a full-support common zero over a characteristic-zero field with positive distinct degrees of gcd one is cyclotomic. These proofs do not certify the local intermediate steps of the manuscript's Section 8.

## Environment

| Component | Version or revision |
| --- | --- |
| Lean on arm64 macOS | 4.37.0, `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| mathlib | v4.37.0, `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` |
| Lean export format | 3.1.0 |
| Nanoda | 0.4.31 |

## Checks

* Lake compiled all 60 CKW modules and the MSW library. Lean then compiled the downstream SectionEight module. The expanded specifications passed with warnings treated as errors. Each of the 17 guarded declarations depends exactly on `propext`, `Classical.choice` and `Quot.sound`. No project proof uses a placeholder, a new axiom or a native decision oracle.
* `leanchecker -v CKW` and `leanchecker -v SectionEight` replayed all 61 modules against their imports with the Lean kernel.
* `leanexport` exported the dependency closure of the 17 declarations listed in [nanoda.json](nanoda.json). The export includes the MSW declarations needed for Section 8. `leanchecker-paranoid --from-export` accepted the export starting from an empty environment.
* Nanoda independently checked 65,630 declarations with no errors under the strict three-axiom allowlist. The [types printed by Nanoda](nanoda-types.txt) suppress proof bodies for readability. Both checkers received the full terms.
* These checks concern the formal statements and proofs. They do not establish priority or constitute a human referee report.

Run `sh verify.sh --external` to repeat the checks with the [pinned tools and dependencies](README.md#reproduce-the-checks). The [run log](verification.log) records the full verification after a joint build of both libraries. The [checksums](SHA256SUMS) cover the inputs, documentation and recorded outputs.

The regenerated export had 566,013,224 bytes and SHA-256 `2fdd4ec1499df3b7cffbbd60a8ad43133d5b95e14f064e9feec17c69917977d7` on this run. The digest identifies the file used in this check. Logical validation uses the statements and proof terms.
