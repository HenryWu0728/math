# Canonical powers one step below the extremal trace index

Working paper · 12 December 2026 · Research project initiated by Zhuoheng Wu, Wuhan University.

[Paper (PDF)](trace-index.pdf) · [LaTeX source](trace-index.tex) · [Figure](runs.pdf) · [Lean 4](lean/) · [All manuscripts](../README.md#manuscript-directory)

## Problem and results

[Hoang and Matsuoka, Conjecture 4.7](https://arxiv.org/html/2610.05150v1#S4) concerns a numerical semigroup ring $R=k[[H]]$ over any field. Let $v$ be its embedding dimension, $\mathfrak m$ its maximal ideal and $K$ the [normalized monomial canonical ideal](trace-index.tex#L92-L110). Define

$$
\sigma(R)=\sup\lbrace j\ge 0:(R:K^j)K^j\supseteq\mathfrak m\rbrace.
$$

Suppose $q=v-2\ge 2$ and $\sigma(R)=q$. [Theorem 1.1](trace-index.tex#L119-L126) states that the type $r$ is two or three, with

$$
r=3\quad\Longleftrightarrow\quad K^q\cong_R\mathfrak m
\quad\Longleftrightarrow\quad \mathfrak m=t^e K^q,
$$

where $e$ is the multiplicity. The last equality uses the stated normalization of $K$.

## Proof guide

[Theorem 1.2](trace-index.tex#L128-L140) organizes the minimal generators into an arithmetic progression and one additional generator. Table 1 gives the four possible families. Section 2 uses a filtration to isolate the additional generator. Section 3 computes the relevant Apéry sets, and §4 proves sufficiency by determining the traces. In [§5](trace-index.tex#L766-L773), the minimal generators of the canonical powers give the type criterion in Theorem 1.1.

## Verification scope

### Lean proofs

The [Lean 4 project](lean/README.md) proves the type and isomorphism criterion and the generator counts in [Theorem 1.1](lean/Rank.lean#L143), as well as both directions of the four-family classification in [Theorem 1.2](lean/RingClassification.lean#L19). The proofs work over an arbitrary field with the normalized monomial canonical ideal of §1. They use no census data.

The [theorem index](lean/DECLARATIONS.md) links to all 659 named theorems, including auxiliary results. The [verification notes](lean/VERIFICATION.md) and [中文导读](lean/GUIDE-ZH.md) explain the scope. In §6 the formalization proves regularity and socle criteria for the fiber cone. The general homological characterizations of Cohen–Macaulay and Gorenstein rings and the construction of a dualizing module are outside its scope.

The audit refers to the [earlier PDF](https://github.com/HenryWu0728/math/blob/c184f550eaade28f3006e3bd83c6f231d178ce8f/trace-index/trace-index.pdf). The statements of §§1–8 are unchanged in the current PDF. The appendix now specifies the public checks and parameter ranges.

### Census certificates

The [standalone checker](verify_certificates.py) checks the [174 records](census-certificates.json) in the first row of the [census table](trace-index.tex#L1192-L1203) through genus 40.

| Family | A | B | C | D | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Certificates | 81 | 71 | 15 | 7 | 174 |

For each record the script checks minimal generators, Apéry sets, the family parameters, traces at $q$ and $q+1$, and the generators of canonical powers through stabilization. It does not rerun the exhaustive census, check the separate parameter grid, or prove the classification.

## Reproduction

For Lean, follow the [build and audit instructions](lean/README.md) from the `lean/` subdirectory. The [full audit log](lean/audit-4.13.0-rc3.txt) records the axiom dependencies. The repository workflow checks file hashes and the census certificates. The [Trace Index Lean workflow](../.github/workflows/trace-lean.yml) fetches the pinned Mathlib build and runs the full axiom audit separately.

For the census certificates, run the following from this folder with Python 3.9 or later and its standard library.

~~~sh
python3 -B verify_certificates.py census-certificates.json
~~~

The final line should read `Verified 174 records.`

To rebuild the PDF, run the [pdfLaTeX instructions](../README.md#rebuild-a-manuscript) from the repository root with `source=trace-index/trace-index.tex`. Keep the figure at `trace-index/runs.pdf`.

## Disclosure and history

OpenAI Codex contributed substantially to the arguments, proofs, writing and verification code. Separate Codex sessions provided internal checks. This manuscript has not undergone external peer review.

[Manuscript revisions](https://github.com/HenryWu0728/math/commits/main/trace-index/trace-index.pdf) · [Repository version history](../README.md#version-history)
