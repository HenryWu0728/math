# A polylogarithmic bound for convex Wigner integrals in four dimensions

Working paper · 14 December 2026 · Research project initiated by Zhuoheng Wu, Wuhan University.

[Paper (PDF)](flandrin-wigner.pdf) · [LaTeX source](flandrin-wigner.tex) · [All manuscripts](../README.md#manuscript-directory)

## Problem and result

[Bennett, Gutiérrez, Nakamura and Oliveira, Question 11.4](https://doi.org/10.1017/fms.2025.10127) asks how the integral of a Wigner distribution over a convex body grows with volume in higher dimensions.

[Theorem 1.1](flandrin-wigner.tex#L69-L75) treats **two spatial variables**. For a convex body $K\subset\mathbb R^4$ and $f\in L^2(\mathbb R^2)$, the proposed estimate is

$$
\left|\int_K W_f(x,\xi)\thinspace dx\thinspace d\xi\right|
\le C\log^6(2+|K|)\thinspace \Vert f\Vert_2^2.
$$

The absolute value comes after integration, so cancellation matters. The theorem is stated for Schwartz functions. The [density argument](flandrin-wigner.tex#L77-L84) extends it to $L^2$. For each $\varepsilon>0$ the logarithmic factor is bounded by $C_\varepsilon(1+|K|)^\varepsilon$.

## Proof guide

1. **Slice the body (§2).** Integrating in one momentum coordinate retains oscillation and reduces the problem to a one-dimensional Weyl operator with a convex phase.
2. **Count competing directions (§§3–4).** Approximate the phase by tangent planes on symmetric sections. In [Lemma 4.1](flandrin-wigner.tex#L259-L261), cyclic monotonicity confines competing centers to a strip. Variation along lines controls the transverse directions.
3. **Reassemble the operator (§§5–6).** Apply the direction count to the input and output wave packets. The two Bessel estimates control the sum of the localized operators.

## Verification scope

The manuscript gives a written argument. It uses no computer calculations and has no accompanying Lean proof. The estimate concerns four-dimensional phase space. Higher spatial dimensions and a bound independent of volume lie outside its scope.

## Reproduction

To rebuild the PDF, run the [pdfLaTeX instructions](../README.md#rebuild-a-manuscript) from the repository root with `source=flandrin-wigner/flandrin-wigner.tex`. The source includes its bibliography and needs no external figures.

## Disclosure and history

OpenAI Codex contributed substantially to the mathematical arguments, proofs and writing. Separate Codex sessions provided internal checks. This manuscript has not undergone external peer review.

[Manuscript revisions](https://github.com/HenryWu0728/math/commits/main/flandrin-wigner/flandrin-wigner.pdf) · [Repository version history](../README.md#version-history)
