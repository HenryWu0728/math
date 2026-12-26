# Lean 4 proof of Melánová–Sturmfels–Winter Conjecture 12

[![MSW Lean](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml)

[Theorem 1.1](MSW.lean) · [Statement and axiom tests](Check.lean) · [Manuscript](../common-zeros.pdf) · [Project guide](../README.md)

## What Lean proves

Fix positive integers $a<b<c$ with $\gcd(a,b,c)=1$ and a primitive cube root $\omega$ in $\mathbb C$. For any nonzero triple $(x,y,z)$, `MSW.conjecture12` proves that the three power sums vanish **if and only if** its projective class occurs in an applicable row.

| Condition | Projective classes |
| --- | --- |
| $2\nmid abc$ | $[0:1:-1]$, $[1:0:-1]$, $[1:-1:0]$ |
| $3\nmid abc$ | $[\omega:\omega^2:1]$, $[\omega^2:\omega:1]$ |

The two rows are independent. Both apply for $(1,5,7)$ and neither applies for $(1,2,3)$. The last coordinate in the second row is normalized to 1. Lean expresses the first point in that row by $x=z\omega$ and $y=z\omega^2$, so the statement works directly on homogeneous representatives. `MSW.classification` gives the equivalent formulation with an existentially quantified primitive cube root.

The scope is Theorem 1.1 of Zhuoheng Wu's *Common zeros of three power sums*. The signed-index extension in Theorem 1.2 and the results in Section 7 are outside this formalization. OpenAI Codex developed the Lean proof.

## Reproduce the verification

Use a checkout of this repository with [elan](https://github.com/leanprover/elan) on the path. Keep the sibling [CKW Lean project](../../ckw-power-sums/lean/) in place. The [Lake configuration](lakefile.toml) imports its field, unit and zero lemmas. The proof does not assume the CKW conjecture. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and mathlib to version 4.37.0.

From the repository root, run

```sh
cd msw-power-sums/lean
lake exe cache get MSW
sh verify.sh --external
```

- [verify.sh](verify.sh) scans the sources for proof placeholders and unchecked declarations, builds `MSW`, runs [Check.lean](Check.lean) with warnings treated as errors and replays all MSW modules with `leanchecker`.
- [Check.lean](Check.lean) restates both conclusions using ordinary complex arithmetic. It requires the axiom list for each proof to be exactly `propext`, `Classical.choice` and `Quot.sound`.
- With `--external`, the script also exports both theorems and their dependencies, checks the export with `leanchecker-paranoid` and [Nanoda](nanoda.json), and checks that both theorem names occur in Nanoda's output. The exported statements are in `.lake/msw.types`. Run `sh verify.sh` to skip the export and external checks.

The [GitHub Actions workflow](../../.github/workflows/msw-lean.yml) runs the full verification on changes to either Lean project or the workflow. The [checksums](SHA256SUMS) cover the project sources and verification files.

## Reading the proof

The key local statement is uniqueness of the symmetric invariants of a hypothetical exceptional point. This lets the proof apply Galois descent directly, without counting lifts as a separate step.

| Step | Main modules |
| --- | --- |
| Classify zeros with a zero coordinate or torsion ratios and reduce to exceptional points | [Triangle](MSW/Triangle.lean), [Classification](MSW/Classification.lean) |
| Pass to a place over two and control units and valuation depths | [Two](MSW/Two.lean), [TwoUnits](MSW/TwoUnits.lean), [DVR](MSW/DVR.lean), [Depth](MSW/Depth.lean) |
| Prove uniqueness for odd degrees | [Odd](MSW/Odd.lean), [OddOrbit](MSW/OddOrbit.lean), [OddEight](MSW/OddEight.lean), [OddHigh](MSW/OddHigh.lean) |
| Reduce mixed parity to cube-root residues and compare lifts | [TwoOdd](MSW/TwoOdd.lean), [DoubleBase](MSW/DoubleBase.lean), [Mixed](MSW/Mixed.lean), [BelowCyclo](MSW/BelowCyclo.lean), [Lift](MSW/Lift.lean) |
| Descend the invariants and bound the remaining possibilities | [Descent](MSW/Descent.lean), [Finite](MSW/Finite.lean), [FiniteK](MSW/FiniteK.lean) |
| Check the recurrence cases and exclude every exception | [Table](MSW/Table.lean), [Certificate](MSW/Certificate.lean), [Global](MSW/Global.lean), [MSW](MSW.lean) |

Lean checks the finite recurrence calculations in the proof. The separate Python experiments in the project guide supply no assumptions to the theorems.
