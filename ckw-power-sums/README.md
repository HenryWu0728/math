# Regular sequences of three power sums

[![CKW Lean](https://github.com/HenryWu0728/math/actions/workflows/ckw-lean.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/ckw-lean.yml)

Zhuoheng Wu · School of Mathematics and Statistics, Wuhan University  
Preprint · 17 December 2026 · 16 pages

[Preprint (PDF)](three-power-sums.pdf) · [LaTeX source](three-power-sums.tex) · [Source ZIP](ckw-hexagon-source.zip) · [Lean proof](lean/CKW.lean) · [Verification record](lean/VERIFICATION.md) · [Exact checks](computations/README.md) · [All manuscripts](../README.md#manuscript-directory)

## Main result

For $0<a<b<c$ with $\gcd(a,b,c)=1$, put $p_n=X^n+Y^n+Z^n$. Theorem 1.1 proves [Conca, Krattenthaler and Watanabe, Conjecture 2.10](https://arxiv.org/pdf/0801.2662#page=6).

$$
p_a,p_b,p_c\text{ form a regular sequence in }\mathbb C[X,Y,Z]\quad\Longleftrightarrow\quad 6\mid abc.
$$

The key observation is local. If $x,y$ are units in $\overline{\mathbb Q}_3$ and three distinct positive integers $n$ satisfy $1+x^n+y^n=0$, then all three integers have the same $3$-adic valuation. In the presence of an even degree, a common projective zero can be normalized to give such units. The gcd condition and divisibility by three then give a contradiction.

## Further results

- **Theorem 7.1.** For fixed degrees with pairwise distinct $3$-adic valuations, a finite calculation over the residue field determines the largest possible minimum of the three valuations of the sums. If the largest two degree valuations differ by $r$, the minimum is at most $1+3^{-r-1}$. The bound is sharp for every pair of gaps. For example, the optimum for degrees $1,72,75$ is $10/9$.
- **Theorem 8.1.** For positive odd degrees $m<n<p$ of gcd one with $3\mid mnp$, a common projective zero with no zero coordinate requires degree valuations $(0,k,k+r)$ in that order, with $k,r\ge1$ and $3\mid r$.
- **Proposition 8.3.** If all three degrees are prime to $3$ and have gcd one, a common zero at units with two coincident residue pairs must be the pair of primitive cube roots of unity.

Section 8 leaves two cases of [Melánová, Sturmfels and Winter, Conjecture 12](https://arxiv.org/pdf/2106.13981#page=6) as Questions 8.2 and 8.4. The subsequent paper [Common zeros of three power sums](../msw-power-sums/README.md) proves the classification and answers both questions in Corollary 6.3. The Lean proofs of both Section 8 statements use this later classification.

## Lean formalization

The [CKW library](lean/CKW.lean) proves Theorems 1.1, 1.2, 6.1 and 7.1 using finite polynomial expansions for the local argument. The [Section 8 module](lean/SectionEight.lean) follows both CKW and MSW in the build order. The two statements are proved as consequences of MSW, without replaying the paper's local proof of Section 8.

For Theorem 6.1, write $S_n=1+x^n+y^n$ for $3$-adic units $x,y$ in $\overline{\mathbb Q}_3$, with $v(3)=1$. For $I=\{a,b,c\}$ write $n=3^{r_n}d_n$ with $3\nmid d_n$. Assume the $r_n$ are not all equal. Let $s$ be the maximum of $0$ and the $v_3(d_j-d_i)$ for $i<j$ with $r_i=r_j$. Then

$$
\min_{n\in I}v(S_n)\le\max\{5/3,1+s\}.
$$

This holds for all $0<a<b<c$ satisfying the valuation hypothesis. For every integer $s\ge 0$, equality occurs even with $\gcd(I)=1$ and $6\mid abc$.

| Declaration | Statement |
| --- | --- |
| [`CKW.ckw`](lean/CKW.lean#L18-L22) | Theorem 1.1, using mathlib’s `RingTheory.Sequence.IsRegular` |
| [`CKW.ckw_zeros`](lean/CKW.lean#L25-L34) | The origin is the only common complex zero if and only if $6\mid abc$ |
| [`CKW.theorem_1_2`](lean/CKW/Theorem12.lean#L76) | Three distinct positive zero indices at fixed units have the same $3$-adic valuation |
| [`CKW.equal_unit_indices`](lean/CKW/Theorem12.lean#L52) | The equivalent norm-one formulation using multiplicity |
| [`CKW.theorem_6_1`](lean/CKW.lean#L36-L48) | The sharp bound and existence of equality for every spacing |
| [`CKW.bound`](lean/CKW/Bound.lean#L129) | The upper bound without coprimality or parity assumptions |
| [`CKW.sharpness`](lean/CKW/Sharpness.lean#L81) | Equality with both arithmetic conditions |
| [`CKW.Sharp.at_zero`](lean/CKW/Sharpness.lean#L34) | $I=\{3,8,33\}$, $S_8=0$ and minimum $5/3$ |
| [`CKW.Sharp.at_positive`](lean/CKW/Sharpness.lean#L51) | $I=\{1,6,3(2+3^s)\}$ for $s\ge 1$, $S_1=S_6=0$ and minimum $1+s$ |
| [`CKW.theorem_7_1`](lean/CKW.lean#L52) | The attained supremum, the exact finite maximum and the uniform bound |
| [`CKW.Profile.finite_test`](lean/CKW/ProfileEntry.lean) | The residue test uses two possible nonzero ternary digits per index |
| [`CKW.profile_sharpness`](lean/CKW/ProfileMax.lean#L93) | Explicit degrees attaining equality for every pair of positive gaps |
| [`CKW.theorem_8_1`](lean/SectionEight.lean#L38) | Both implications of Theorem 8.1, with the three projective boundary classes |
| [`CKW.proposition_8_3`](lean/SectionEight.lean#L131) | The two primitive cube roots for any of the three possible residue coincidences |

[CheckLocal.lean](lean/CheckLocal.lean) checks both formulations of Theorem 1.2 in isolation. See the [standalone commands](lean/README.md#theorem-12-on-its-own). [Check.lean](lean/Check.lean) checks the remaining statements, including the optimum $10/9$ for $1,72,75$. The two tests guard 19 declarations against changes to their axiom dependencies. Each uses only `propext`, `Classical.choice` and `Quot.sound`. The independent Nanoda checker verified all 65,681 declarations in the exported dependency graph.

[GitHub Actions](https://github.com/HenryWu0728/math/actions/workflows/ckw-lean.yml) runs the full verification on pushes and pull requests that change either power-sum Lean project or the CKW workflow. You can also start a run manually. To reproduce it with Lean 4.37.0, run these commands from the repository root.

```sh
(cd msw-power-sums/lean && lake exe cache get CKW MSW)
cd ckw-power-sums/lean
sh verify.sh --external
```

For the Lean-only checks, use `sh verify.sh`. See the [proof map and external checker instructions](lean/README.md) and the [verification log](lean/verification.log).

## Reading the proof

| Pages | Argument |
| --- | --- |
| 1–2 | Theorems 1.1 and 1.2 and the reduction to units at 3 |
| 2–4 | A multiple of 3 determines both the valuation of a local parameter and coefficients in a truncated polynomial ring |
| 5–6 | A binomial expansion restricts when two degrees prime to 3 can give simultaneous zeros |
| 6–9 | Sections 4 and 5 exclude both divisibility patterns. Remark 5.1 shows why the quadratic term in (5.3) matters |
| 9–11 | Theorem 6.1 gives a sharp bound for approximate zeros and examples attaining it |
| 11–12 | Theorem 7.1 computes the optimum for distinct degree valuations |
| 13–15 | Section 8 studies the possible common projective zeros beyond regularity |
| 15–16 | Appendix A proves the regularity criterion and the local prerequisites |

The [source ZIP](ckw-hexagon-source.zip) contains only `main.tex`, byte-for-byte identical to [three-power-sums.tex](three-power-sums.tex). Both build with pdfLaTeX. See the [previous edition](https://github.com/HenryWu0728/math/tree/573a6b3334cfbee8eedb51e7ca2e6b75f90e60fc/ckw-power-sums) for the original presentation.

## Verification

OpenAI Codex contributed substantially to the mathematical arguments, writing, software and formalization. Separate Codex sessions reviewed the proofs internally. Google Gemini provided editorial suggestions. The manuscript has not undergone external peer review. No priority claim is made.

The proof is independent of computation. The [optional checks](computations/README.md) test the local expansions and sharpness examples, and separately exclude common zeros by modular elimination for all 80,954 eligible triples with $c\le100$. See the [build instructions](../README.md#rebuild-a-manuscript) to compile the standalone TeX file.
