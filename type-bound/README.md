# Embedding dimension and type of Frobenius generalized numerical semigroups

Working paper · 12 December 2026 · Research project initiated by Zhuoheng Wu, Wuhan University.

[Paper (PDF)](type-bound.pdf) · [LaTeX source](type-bound.tex) · [Figure](figures/genus8.pdf) · [All manuscripts](../README.md#manuscript-directory)

## Problem and results

[Bhardwaj and Cisto, Conjecture 3.5](https://arxiv.org/pdf/2505.11091#page=11) asks whether an almost symmetric generalized numerical semigroup in $\mathbb N^d$ with $2d+2$ minimal generators has type at most three. The type counts pseudo-Frobenius elements.

[Corollary 1.2](type-bound.tex#L81-L86) gives the sharp bound $t(S)\le 4-d$ for $1\le d\le 3$ and excludes $d\ge 4$. The one-dimensional bound is due to [Moscariello](https://arxiv.org/abs/1507.05949).

For $d\ge 2$, [Theorem 1.1](type-bound.tex#L72-L79) treats any cofinite submonoid with a unique coordinatewise maximal gap and embedding dimension $e(S)\le 3d$. The proposed list of pairs $(e(S),t(S))$ is

$$
(2d,1),\quad (3d-1,1),\quad (3d,1),\quad (3d,2).
$$

## Proof guide

Sections 2–4 count the mixed generators forced by missing coordinate unit vectors. With one missing unit vector, reflection in a coordinate plane forces symmetry in the low-generator case. Section 5 constructs examples, §6 describes the type-two endpoint, and §7 handles four generators in dimension one.

## Verification scope

The [Lean development](TypeBound.lean) uses Lean 4.19.0 and its standard library. Section 8 of the paper distinguishes the formal statements from the written constructions.

| Claim | Lean declaration |
| --- | --- |
| Restrictions on the pairs in Theorem 1.1 | [BC.GNS.threshold](TypeBound.lean#L2508-L2513) |
| Type at most three in Conjecture 3.5 | [BC.GNS.conjecture_3_5](TypeBound.lean#L2523-L2526) |
| Stronger bounds for $d\ge 2$ at $2d+2$ generators | [BC.GNS.frobenius_bound](TypeBound.lean#L2516-L2520) |
| Examples attaining the sharp bounds for $d=1,2,3$ | [BC.Sharpness.attained](TypeBound.lean#L3586-L3591) |
| Both directions of the type-two criterion at $3d$ | [BC.GNS.typeTwo_iff](TypeBound.lean#L3337-L3339) |

The uniform constructions realizing all four pairs in every dimension $d\ge 2$ and the genus generating function have written proofs. The Lean witnesses above concern sharpness at $2d+2$ generators.

## Reproduction

From this folder, check the Lean version and run the proof. The file prints the axioms used by the main declarations.

~~~sh
lean --version
lean -t0 -j1 -DwarningAsError=true TypeBound.lean
~~~

To rebuild the PDF, run the [pdfLaTeX instructions](../README.md#rebuild-a-manuscript) from the repository root with `source=type-bound/type-bound.tex`. Keep the figure at `type-bound/figures/genus8.pdf`.

## Disclosure and history

OpenAI Codex contributed substantially to the arguments, proofs, writing and verification code. Separate Codex sessions provided internal checks. This manuscript has not undergone external peer review.

[Manuscript revisions](https://github.com/HenryWu0728/math/commits/main/type-bound/type-bound.pdf) · [Repository version history](../README.md#version-history)
