# Embedding dimension and type of Frobenius generalized numerical semigroups

Working paper · 12 December 2026 · Revised 16 December 2026 · Research project initiated by Zhuoheng Wu, Wuhan University.

[Paper (PDF)](type-bound.pdf) · [LaTeX source](type-bound.tex) · [Figure 2](figures/genus8.pdf) · [All manuscripts](../README.md#manuscript-directory)

## Problem and results

[Bhardwaj and Cisto, Conjecture 3.5](https://arxiv.org/pdf/2505.11091#page=11) asks whether an almost symmetric generalized numerical semigroup in $\mathbb N^d$ with $2d+2$ minimal generators has type at most three. The type counts pseudo-Frobenius elements.

[Corollary 1.2](type-bound.tex#L83-L88) gives the sharp bound $t(S)\le 4-d$ for $1\le d\le 3$ and excludes $d\ge 4$. The one-dimensional bound is due to [Moscariello](https://arxiv.org/abs/1507.05949).

For $d\ge 2$, [Theorem 1.1](type-bound.tex#L74-L81) treats any cofinite submonoid with a unique coordinatewise maximal gap and embedding dimension $e(S)\le 3d$. The proposed list of pairs $(e(S),t(S))$ is

$$
(2d,1),\quad (3d-1,1),\quad (3d,1),\quad (3d,2).
$$

## Proof guide

Sections 2–4 count the mixed generators forced by missing coordinate unit vectors. With one missing unit vector, reflection in a coordinate plane forces symmetry in the low-generator case. [Figure 1](type-bound.pdf#page=8) shows how filling one gap changes the reflection of $(1,3)$. Section 5 constructs examples, §6 classifies the pseudo-symmetric cases, and [§7](type-bound.tex#L470-L522) gives a counting proof of Moscariello’s four-generator bound. Section 9 asks how soon type three or higher can occur above $3d$.

## Verification scope

The [Lean development](TypeBound.lean) uses Lean 4.19.0 and its standard library. [Section 8](type-bound.pdf#page=12) links each formal statement to the source and identifies the written proofs and separate computations.

| Claim | Lean declaration |
| --- | --- |
| Restrictions on the pairs in Theorem 1.1 | [BC.GNS.threshold](TypeBound.lean#L2508-L2513) |
| Type at most three in Conjecture 3.5 | [BC.GNS.conjecture_3_5](TypeBound.lean#L2523-L2526) |
| Stronger bounds for $d\ge 2$ at $2d+2$ generators | [BC.GNS.frobenius_bound](TypeBound.lean#L2516-L2520) |
| Examples attaining the sharp bounds for $d=1,2,3$ | [BC.Sharpness.attained](TypeBound.lean#L3586-L3591) |
| Both directions of the type-two criterion at $3d$ | [BC.GNS.typeTwo_iff](TypeBound.lean#L3337-L3339) |
| Minimal generators and pseudo-Frobenius elements for the classified shapes | [BC.Shape.minimal](TypeBound.lean#L3137) and [BC.Shape.pf](TypeBound.lean#L2845) |
| Four-generator bound in §7 | [BC.NS.fourBound](TypeBound.lean#L883-L888) |

The uniform constructions realizing all four pairs in every dimension $d\ge 2$ and the genus generating function have written proofs. The Lean witnesses above concern sharpness at $2d+2$ generators. The counts in Tables 1 and 2 come from separate computations.

Section 7 fixes one factorization per row and counts empty pairs. Lean marks positions using all possible factorizations and the comparison rule. Both arguments prove the same bound. The specific injection in §7 is outside the formalization.

## Reproduction

From this folder, check the Lean version and run the proof. The file prints the axioms used by the main declarations.

~~~sh
lean --version
lean -t0 -j1 -DwarningAsError=true TypeBound.lean
~~~

To rebuild the PDF, run the [pdfLaTeX instructions](../README.md#rebuild-a-manuscript) from the repository root with `source=type-bound/type-bound.tex`. Figure 1 uses TikZ directly in the source. Keep Figure 2 at `type-bound/figures/genus8.pdf`.

## Disclosure and history

OpenAI Codex contributed substantially to the arguments, proofs, writing and verification code. Separate Codex sessions checked the reflection arguments, the tie rule in §7, the formal statements and the genus-31 counts. This manuscript has not undergone external peer review.

[Manuscript revisions](https://github.com/HenryWu0728/math/commits/main/type-bound/type-bound.pdf) · [Repository version history](../README.md#version-history)
