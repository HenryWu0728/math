# Common zeros of three power sums

Zhuoheng Wu · School of Mathematics and Statistics, Wuhan University  
Preprint · 26 December 2026 · 23 pages

[![MSW Lean](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml)

[Lean 4 proofs](lean/MSW.lean) · [Preprint (PDF)](common-zeros.pdf) · [LaTeX source](common-zeros.tex) · [Source ZIP](msw-hexagon-source.zip) · [Exact checks](verify.py) · [All manuscripts](../README.md#manuscript-directory)

## Common projective zeros

Let $p_j=X^j+Y^j+Z^j$ and let $\omega$ be a primitive cube root of unity. For $0<a<b<c$ with $\gcd(a,b,c)=1$, Theorem 1.1 proves [Melánová, Sturmfels and Winter, Conjecture 12](https://arxiv.org/pdf/2106.13981#page=6). The common zeros of $p_a,p_b,p_c$ in the complex projective plane are precisely the points in the applicable rows of the table.

| Condition | Points |
| --- | --- |
| All three degrees are odd | $[1:-1:0]$, $[1:0:-1]$, $[0:1:-1]$ |
| No degree is divisible by three | $[1:\omega:\omega^2]$, $[1:\omega^2:\omega]$ |

Both rows can apply. The zero set is empty exactly when $6\mid abc$, recovering the [CKW regularity criterion](../ckw-power-sums/README.md). [Corollary 6.3](lean/MSW/Corollary63.lean#L134) answers Questions 8.2 and 8.4 of that paper.

## Integer indices

Theorem 1.2 allows negative exponents. If $X,Y,Z$ are nonzero complex numbers and at least one coordinate ratio is not a root of unity, then

$$
\#\{n\in\mathbb Z : X^n+Y^n+Z^n=0\}\le 2.
$$

The three roots of $T^3+T-1$ attain this bound at $n=1,11$. When all coordinate ratios are roots of unity and at least one power sum vanishes, the zero indices form $d\mathbb Z\setminus 3d\mathbb Z$ for some positive integer $d$.

## How the proof works

- **Sections 2–5 and Appendices A–B.** At the prime two, the local equations leave at most six ordered projective points with nonzero coordinates and a nontorsion ratio. For odd degrees there are at most six residue pairs, each with at most one lift. For mixed parity there are two possible residue pairs, each with at most three lifts.
- **Section 6.** Any such point already has six distinct permutations. Its unordered projective triple would therefore be invariant under Galois. Symmetric invariants and explicit cubic recurrences rule out this possibility.
- **Section 7.** Theorems 7.1 and 7.2 compute the generic degree of $(p_a,p_b,p_c)$ and two saturation indices. When the residue classes modulo three are exactly $1,2$, the correction term in [MSW, Conjecture 14](https://arxiv.org/pdf/2106.13981#page=7) requires the local multiplicity at a cube-root point. For all-odd triples in this case, the global index in the original definition is strictly larger. For $(1,5,7)$ the generic number of ordered solutions is 18, whereas the global index gives 10.

## Lean verification

[MSW.conjecture12](lean/MSW.lean) proves both directions of Theorem 1.1 for arbitrary positive degrees under the stated hypotheses. It lists all five possible classes explicitly. [Check.lean](lean/Check.lean) tests this statement and the equivalent formulation with an existentially quantified cube root.

[MSW.theorem_1_2](lean/MSW.lean) bounds the number of zeros over all integer indices. [MSW.sharpness](lean/MSW.lean) constructs three distinct nonzero roots of $T^3+T-1$, verifies the condition on their ratios and proves that the only integer zeros occur at $1$ and $11$.

[MSW.corollary_6_3](lean/MSW/Corollary63.lean#L134) rules out the exceptional odd-degree solutions at three. For degrees prime to three, a common unit zero must be the two primitive cube roots. They reduce to $(1,1)$, with common tangent line $X+Y=2$. The [standalone checks](lean/CheckCorollary63.lean) also verify that no residue point with three distinct tangent lines can lift.

[MSW.theorem_7_1](lean/MSW.lean#L125) counts ordered affine solutions for general data. [MSW.theorem_7_2](lean/MSW.lean#L135) identifies the first stabilization of each ideal quotient chain. The [joint result](lean/MSW.lean#L114) gives the additive degree identity and tests every power of $t$ on one nonempty Zariski open set. For $(1,5,7)$ the [statement tests](lean/Check.lean#L99) derive degree 18 and indices 1 and 5.

The [verification guide](lean/README.md) maps the proof to the source files and gives the commands used by [GitHub Actions](../.github/workflows/msw-lean.yml) to build the project, audit its axioms and replay the proof with Lean and Nanoda.

## Reproduction

The [source ZIP](msw-hexagon-source.zip) contains only `main.tex`, identical to [common-zeros.tex](common-zeros.tex). The bibliography is embedded. Follow the [pdfLaTeX build instructions](../README.md#rebuild-a-manuscript) to compile the paper.

From the repository root, run the following with Python 3.9 or later. Both scripts use only the standard library.

~~~sh
python3 -B msw-power-sums/verify.py
python3 -B msw-power-sums/computations/local_index.py
~~~

The [primary checker](verify.py) reproduces the recurrence tables in Section 6 and checks polynomial identities and orders in both appendices. The [local calculations](computations/local_index.py) test the coordinate-point lengths and nilpotency indices for all 549 primitive all-odd triples with $c\le31$ and five specified examples.

Three further checks were tested with Python 3.13, python-flint 0.9.0 and SymPy 1.14.0.

~~~sh
python3 -B msw-power-sums/computations/second_check.py
python3 -B msw-power-sums/computations/homogeneous.py
python3 -B msw-power-sums/computations/signed_test.py
~~~

- [The second checker](computations/second_check.py) tests 7,680 local equations, recomputes the five remainders in Appendix A and checks the affine example in Section 7.
- [The homogeneous calculation](computations/homogeneous.py) checks the two stabilization indices for $(1,5,7)$ by exact matrix ranks.
- [Direct elimination](computations/signed_test.py) checks all 25,106 primitive triples $a<b<c$ with $a\ne0$, $b>0$ and $\max(|a|,c)\le36$, including 19,027 with mixed signs.

The finite experiments illustrate the argument. The proof in the paper applies to arbitrary degrees.

## Review status

OpenAI Codex developed the arguments, performed the computations and prepared the manuscript. A separate Codex session reviewed the proof and independently checked the calculations. The manuscript has not undergone external peer review. Codex also developed the Lean proofs of Theorems 1.1, 1.2, 7.1 and 7.2 and Corollary 6.3, reusing auxiliary lemmas from the [CKW Lean project](../ckw-power-sums/lean/README.md).
