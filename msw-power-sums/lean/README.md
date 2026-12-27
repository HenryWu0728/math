# Common zeros of three power sums in Lean 4

[![MSW Lean](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml)

[Theorems 1.1 and 1.2](MSW.lean) · [Statement and axiom tests](Check.lean) · [Manuscript](../common-zeros.pdf) · [Project guide](../README.md)

## Theorem 1.1 · Melánová–Sturmfels–Winter Conjecture 12

Fix positive integers $a<b<c$ with $\gcd(a,b,c)=1$ and a primitive cube root $\omega$ in $\mathbb C$. For any nonzero triple $(x,y,z)$, `MSW.conjecture12` proves that the three power sums vanish **if and only if** its projective class occurs in an applicable row.

| Condition | Projective classes |
| --- | --- |
| $2\nmid abc$ | $[0:1:-1]$, $[1:0:-1]$, $[1:-1:0]$ |
| $3\nmid abc$ | $[\omega:\omega^2:1]$, $[\omega^2:\omega:1]$ |

The two rows are independent. Both apply for $(1,5,7)$ and neither applies for $(1,2,3)$. The last coordinate in the second row is normalized to 1. Lean expresses the first point in that row by $x=z\omega$ and $y=z\omega^2$, so the statement works directly on homogeneous representatives. `MSW.classification` gives the equivalent formulation with an existentially quantified primitive cube root.

## Theorem 1.2 · Integer indices and sharpness

For nonzero complex $x,y,z$, let $E$ be the set of all $n$ in $\mathbb Z$ such that $x^n+y^n+z^n=0$. If at least one of $x/y,y/z,x/z$ is not a root of unity, `MSW.theorem_1_2` proves $|E|\le 2$. The Lean statement uses `Set.encard`, which assigns infinite sets the value $\infty$. In particular the bound proves finiteness.

`MSW.sharpness` exhibits the three distinct roots of $T^3+T-1$. It checks all the hypotheses and proves that $E$ consists of exactly $1$ and $11$. The [construction](MSW/SignedSharp.lean) uses the identity $u^{11}=-2+5u-3u^2$ at a root $u$. The upper bound then excludes all other integers, including negative ones.

These proofs cover Theorems 1.1 and 1.2 of Zhuoheng Wu's *Common zeros of three power sums*. Section 7 remains outside this formalization. OpenAI Codex developed the Lean proofs.

## Reproduce the verification

Use a checkout of this repository with [elan](https://github.com/leanprover/elan) on the path. Keep the sibling [CKW Lean project](../../ckw-power-sums/lean/) in place. The [Lake configuration](lakefile.toml) imports its field, unit and zero lemmas. The proof does not assume the CKW conjecture. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and mathlib to version 4.37.0.

From the repository root, run

```sh
cd msw-power-sums/lean
lake exe cache get MSW
sh verify.sh --external
```

- [verify.sh](verify.sh) scans the sources for proof placeholders and unchecked declarations, builds `MSW`, runs [Check.lean](Check.lean) with warnings treated as errors and replays all MSW modules with `leanchecker`.
- [Check.lean](Check.lean) tests both forms of the projective classification, the integer bound and sharpness. The last two tests express the root-of-unity condition using mathlib's `IsOfFinOrder`. It requires the axiom list for each proof to be exactly `propext`, `Classical.choice` and `Quot.sound`.
- With `--external`, the script also exports all four declarations and their dependencies, checks the export with `leanchecker-paranoid` and [Nanoda](nanoda.json), and checks that all four theorem names occur in Nanoda's output. The exported statements are in `.lake/msw.types`. Run `sh verify.sh` to skip the export and external checks.

The [GitHub Actions workflow](../../.github/workflows/msw-lean.yml) runs the full verification on changes to either Lean project or the workflow. The [checksums](SHA256SUMS) cover the project sources and verification files.

## Reading the proof

### Positive degrees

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

### Integer indices

The [reduction](MSW/SignedReduction.lean) orders three hypothetical integer zeros, handles index zero separately, and inverts the coordinates if the middle index is negative. Removing a common divisor leaves the positive case or a triple $(-a,b,c)$ with $a>0$ and $0<b<c$. The absolute value of the negative index may equal a positive index.

1. [SignedAtTwo](MSW/SignedAtTwo.lean) shows that all coordinate ratios are units at every finite place. The positive equation forces the largest absolute value to occur at least twice. The negative equation gives the same conclusion for the smallest.
2. [ZPower](MSW/ZPower.lean) implements integer powers in the valuation ring and proves compatibility with ordinary field powers on units. [ZSecant](MSW/ZSecant.lean), [ZBelowGaps](MSW/ZBelowGaps.lean) and [ZRaw](MSW/ZRaw.lean) control differences at signed indices.
3. [ZOdd](MSW/ZOdd.lean) compares the local invariants for three odd indices. For mixed parity, [ZMixed](MSW/ZMixed.lean) reduces to cube-root residues using [ZMixedIntegral](MSW/ZMixedIntegral.lean) and [ZDoubleBase](MSW/ZDoubleBase.lean). [ZCyclo](MSW/ZCyclo.lean) proves uniqueness over these residues.
4. [SignedDescent](MSW/SignedDescent.lean) descends the invariants, proves integrality and transfers the conclusion to complex points. [SignedGlobal](MSW/SignedGlobal.lean) and [SignedRec](MSW/SignedRec.lean) exclude the remaining cases by cubic recurrences.
5. [MSW](MSW.lean) combines the two sign patterns. [SignedSharp](MSW/SignedSharp.lean) supplies the cubic example.
