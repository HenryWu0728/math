# Common zeros of three power sums in Lean 4

[![MSW Lean](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml)

[Theorems 1.1, 1.2, 7.1 and 7.2](MSW.lean) · [Corollary 6.3](MSW/Corollary63.lean) · [Statement and axiom tests](Check.lean) · [Manuscript](../common-zeros.pdf) · [Project guide](../README.md)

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

## Corollary 6.3 · Lifting at three

[MSW.corollary_6_3](MSW/Corollary63.lean#L134) answers Questions 8.2 and 8.4 of the CKW paper. Assume $0<a<b<c$ and $\gcd(a,b,c)=1$.

* [Part (i)](MSW/Corollary63.lean#L83) treats odd $a,b,c$. No $x,u$ in $\overline{\mathbb Q}_3$ with $x\ne 0$ and $v_3(x)>0$ solve $u^j=1+x^j$ for $j=a,b,c$. The proof also rules out $u=0$ before applying the classification.
* [Part (ii)](MSW/Corollary63.lean#L110) assumes $3\nmid abc$. At a common unit zero of $1+x^j+y^j$, both coordinates are primitive cube roots and $y=x^2$. The residue point is $(1,1)$. The [partial derivatives](MSW/ResidueTangent.lean) give the same tangent line $X+Y=2$ for all three curves. [MSW.no_distinct_tangent_lift](MSW/Corollary63.lean#L148) states the resulting obstruction directly for a prescribed residue point.

The [elimination argument](MSW/Corollary63.lean#L27) proves that both coordinates are algebraic over $\mathbb Q$. A single embedding into $\mathbb C$ preserves the three equations. The [positive-degree classification](MSW/Positive.lean#L35) then yields the two primitive cube roots. This import path uses the unit criterion and residue field from CKW. It is independent of the signed and generic results and the downstream CKW Section 8 module.

To check just the corollary, run the following from this directory. [CheckCorollary63.lean](CheckCorollary63.lean) expands the normalized valuation, the equations and the linear equations of the tangents.

```sh
lake exe cache get MSW.Corollary63
lake build MSW.Corollary63
lake env lean -DwarningAsError=true CheckCorollary63.lean
```

To replay the four declarations in isolation, continue with

```sh
lake env leanexport MSW.Corollary63 -- MSW.corollary_6_3 MSW.corollary_6_3_i \
  MSW.corollary_6_3_ii MSW.no_distinct_tangent_lift > .lake/corollary63.ndjson
lake env leanchecker-paranoid --from-export .lake/corollary63.ndjson
: > .lake/corollary63.types
lake env nanoda_bin nanoda-corollary63.json
```

## Theorems 7.1 and 7.2 · Generic degree and stabilization

Keep the hypotheses on $a,b,c$ from Theorem 1.1. The [joint theorem](MSW.lean#L114) produces a nonzero polynomial $D$ in the three target coordinates. Every target $(A,B,C)$ with $D(A,B,C)\ne0$ satisfies both conclusions. [Generically.exists_point](MSW/General.lean) checks that this open set is nonempty.

- [MSW.theorem_7_1](MSW.lean#L125) counts **ordered** complex triples satisfying $p_a=A$, $p_b=B$, $p_c=C$. Their number is $abc-3ab\,\mathbf{1}_{2\nmid abc}-2\mu$. The joint theorem first proves finiteness and an additive equality in the natural numbers.
- [MSW.theorem_7_2](MSW.lean#L135) gives the least $k$ with $(J:t^k)=(J:t^{k+1})$. It treats both the homogeneous ideal $I=(p_a-At^a,p_b-Bt^b,p_c-Ct^c)$ and $I^\circ=I:(XYZ)^\infty$. The [saturation](MSW/Stabilize.lean) uses membership of $f(XYZ)^n$ in $I$ for some $n$.

| Degrees modulo 3 | $\mu$ | Index of $I^\circ$ |
| --- | --- | --- |
| Some degree is divisible by 3 | 0 | 0 |
| All have the same nonzero residue | $2a$ | $a$ |
| Both nonzero classes occur and no degree is divisible by 3 | $\min(d,2s)$ | $\min(d,2s)$ |

In the last row $s$ is the degree in the singleton class and $d$ is the smaller degree in the repeated class. The [definitions](MSW/Chart.lean) simplify the minimum to $a$ when $s$ is $b$ or $c$. The original ideal has the same index if $abc$ is even. For odd $abc$ its index is $a+b-\gcd(a,b)$. The [(1,5,7) test](Check.lean#L99) derives 18 affine solutions, saturated index 1 and original index 5 on a common open set.

OpenAI Codex developed the Lean proofs for Zhuoheng Wu's *Common zeros of three power sums*.

## Reproduce the verification

Use a checkout of this repository with [elan](https://github.com/leanprover/elan) on the path. Keep the sibling [CKW Lean project](../../ckw-power-sums/lean/) in place. The [Lake configuration](lakefile.toml) imports its field, unit, valuation and zero lemmas. The proof does not assume the CKW conjecture. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and mathlib to version 4.37.0.

From the repository root, run

```sh
cd msw-power-sums/lean
lake exe cache get MSW
sh verify.sh --external
```

- [verify.sh](verify.sh) scans the sources for proof placeholders and unchecked declarations, builds `MSW`, runs [Check.lean](Check.lean) and [CheckCorollary63.lean](CheckCorollary63.lean) with warnings treated as errors and replays all MSW modules with `leanchecker`.
- [Check.lean](Check.lean) tests both forms of the projective classification, the integer bound, sharpness and both Section 7 theorems. The signed tests use mathlib's `IsOfFinOrder`. The Section 7 tests expand the generic quantifier, the affine equations, saturation and the ideal quotients. It requires the axiom list for each proof to be exactly `propext`, `Classical.choice` and `Quot.sound`.
- With `--external`, the script also exports all eleven declarations and their dependencies, checks the export with `leanchecker-paranoid` and [Nanoda](nanoda.json), and checks that all eleven theorem names occur in Nanoda's output. The exported statements are in `.lake/msw.types`. Run `sh verify.sh` to skip the export and external checks.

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

### Generic fibers and ideal quotients

1. [General](MSW/General.lean) excludes the exceptional data using algebraic dependence and a nonzero Jacobian alternant. [AvoidPlane](MSW/AvoidPlane.lean) proves that the chart $X+2Y+3Z=1$ contains every projective solution after rescaling.
2. [BezChain](MSW/BezChain.lean), [BezRegular](MSW/BezRegular.lean), [BezHilbert](MSW/BezHilbert.lean) and [Bezout](MSW/Bezout.lean) prove a four-variable Bézout lemma by Koszul relations and finite differences of the Hilbert function. The quotient on this chart has dimension $abc$.
3. [Enumerate](MSW/Enumerate.lean) lists the complex points, using Theorem 1.1 at infinity. [Factors](MSW/Factors.lean) splits the algebra into local factors. [Affine](MSW/Affine.lean) proves that each affine factor has length one.
4. [CoordWalk](MSW/CoordWalk.lean) reduces monomials by following their exponents modulo $a+b$. [CoordJets](MSW/CoordJets.lean) supplies the matching dimension bound using truncated polynomials. [Coord](MSW/Coord.lean) concludes that each coordinate point contributes length $ab$ with exact order $a+b-\gcd(a,b)$ for $t$. [CubeChart](MSW/CubeChart.lean) identifies the local algebras at the cube-root points by explicit maps to and from [truncated polynomial models](MSW/CubeModel.lean).
5. [Stabilize](MSW/Stabilize.lean) transfers the homogeneous ideal quotients to the chart. [ProductIndex](MSW/ProductIndex.lean) tests them on each surviving local factor. [SectionSeven](MSW/SectionSeven.lean) combines the sum of the lengths and the maximum of the local orders.
