# Picard groups of surfaces through a multiple curve

Working paper · 14 December 2026 · Research project initiated by Zhuoheng Wu, Wuhan University.

[Paper (PDF)](multiple-curve.pdf) · [LaTeX source](multiple-curve.tex) · [All manuscripts](../README.md#manuscript-directory)

## Problem and result

[Brevik and Nollet, Conjecture 5.1](https://doi.org/10.1017/nmj.2026.10139) asks whether a prescribed multiple curve supplies exactly one generator in addition to the hyperplane class on a very general surface of sufficiently high degree.

Let $C=V(f,g)$ be a smooth complete intersection curve in $\mathbb P^3_{\mathbb C}$ and $Z=V(f^r,g^s)$ for integers $r,s\ge 2$. For

$$
d\ge\max(r\deg f,s\deg g)+3,
$$

[Theorem 1.1](multiple-curve.tex#L75-L87) states that a very general surface of degree $d$ $Y$ containing $Z$ is integral, that $Z$ is an effective Cartier divisor on $Y$, and that

$$
\mathrm{Pic}(Y)=\mathbb Z[\mathcal O_Y(1)]\oplus\mathbb Z[\mathcal O_Y(Z)].
$$

Here **very general** excludes a countable union of proper Zariski-closed subsets of the parameter space.

## Proof guide

A rank computation alone leaves open the index of the proposed subgroup. The argument addresses the two issues separately.

- **Index (§2).** Weak Lefschetz with finite coefficients gives independence of the two Chern classes modulo every prime.
- **Rank (§§3–4).** The normalized blowup and the theorem of Ravindra and Srinivas give the upper bound on the rank.
- **A special case (§5).** The [descent argument](multiple-curve.tex#L327-L338) treats equal powers on a line. For $Z=V(x^2,y^2)$ and even $d\ge 6$, a nontrivial line bundle of order two on the exceptional curve rules out index two.

## Verification scope

The manuscript gives a written argument without computer calculations. No formal proof accompanies it. The degree bound is sufficient. The statement makes no assertion about all members of the linear system or the optimal degree threshold.

## Reproduction

To rebuild the PDF, run the [pdfLaTeX instructions](../README.md#rebuild-a-manuscript) from the repository root with `source=multiple-curve/multiple-curve.tex`. The source includes its bibliography and needs no external figures.

## Disclosure and history

OpenAI Codex contributed substantially to the mathematical arguments, proofs and writing. Separate Codex sessions provided internal checks. This manuscript has not undergone external peer review.

[Manuscript revisions](https://github.com/HenryWu0728/math/commits/main/multiple-curve/multiple-curve.pdf) · [Repository version history](../README.md#version-history)
