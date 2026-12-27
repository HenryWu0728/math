# Mathematics

Seven AI-assisted research projects initiated by Zhuoheng Wu. Each project guide links to the manuscripts, LaTeX sources and supporting evidence.

## Manuscript directory

| Project and guide | Area | Verification scope |
| --- | --- | --- |
| [Common zeros of three power sums · MSW 12](msw-power-sums/README.md) | Number theory and algebraic geometry | [Lean 4 proofs of Theorems 1.1, 1.2, 7.1 and 7.2](msw-power-sums/lean/MSW.lean) · [Corollary 6.3](msw-power-sums/lean/MSW/Corollary63.lean) · [Preprint](msw-power-sums/common-zeros.pdf) · [TeX](msw-power-sums/common-zeros.tex) · [ZIP](msw-power-sums/msw-hexagon-source.zip) · [Exact checks](msw-power-sums/README.md#reproduction) |
| [Three power sums · CKW 2.10](ckw-power-sums/README.md) | Commutative algebra and number theory | [Lean 4 proofs of Theorems 1.1, 1.2, 6.1 and 7.1](ckw-power-sums/lean/CKW.lean) · [Theorem 8.1 and Proposition 8.3](ckw-power-sums/lean/SectionEight.lean) · [Preprint](ckw-power-sums/three-power-sums.pdf) · [TeX](ckw-power-sums/three-power-sums.tex) · [ZIP](ckw-power-sums/ckw-hexagon-source.zip) · [Exact checks](ckw-power-sums/computations/README.md) |
| <a id="integral-pythagoras-numbers-and-root-discriminants"></a>[Integral Pythagoras numbers](integral-pythagoras/README.md) | Algebraic number theory | Written proofs and [finite checks](integral-pythagoras/README.md#reproduction) |
| <a id="a-polylogarithmic-bound-for-convex-wigner-integrals-in-four-dimensions"></a>[Flandrin-type inequalities](flandrin-wigner/README.md) | Harmonic analysis | Written proof |
| <a id="picard-groups-of-surfaces-through-a-multiple-curve"></a>[Picard groups of surfaces](multiple-curve/README.md) | Algebraic geometry | Written proof |
| <a id="embedding-dimension-and-type-of-frobenius-generalized-numerical-semigroups"></a>[Bhardwaj–Cisto 3.5](type-bound/README.md) | Numerical semigroups | [Lean 4](type-bound/README.md#verification-scope) and written proofs |
| <a id="canonical-powers-one-step-below-the-extremal-trace-index"></a>[Hoang–Matsuoka 4.7](trace-index/README.md) | Commutative algebra | [Lean 4](trace-index/lean/VERIFICATION.md) and [174 examples](trace-index/README.md#census-certificates) |

## Review status

OpenAI Codex contributed substantially to the mathematical arguments, writing, software and formalization. Separate Codex sessions reviewed the arguments internally. **None of the manuscripts has undergone external peer review.** No claim of priority is made.

## Research summaries

[Browse all papers and source files](GUIDE.md#manuscript-directory) · [Read the seven summaries](GUIDE.md#research-summaries)

## Reproduction and verification

[![Manuscripts, files, TypeBound Lean and certificates](https://github.com/HenryWu0728/math/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/verify.yml)
[![MSW Lean](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml)
[![CKW Lean](https://github.com/HenryWu0728/math/actions/workflows/ckw-lean.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/ckw-lean.yml)
[![Trace Index Lean](https://github.com/HenryWu0728/math/actions/workflows/trace-lean.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/trace-lean.yml)
[![Integral Pythagoras checks](https://github.com/HenryWu0728/math/actions/workflows/pythagoras.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/pythagoras.yml)

The [MSW workflow](https://github.com/HenryWu0728/math/actions/workflows/msw-lean.yml) verifies Conjecture 12, the sharp bound of two zero indices over $\mathbb Z$, the two lifting obstructions at three, the generic degree and both stabilization indices. It checks eleven declarations, audits their axioms and replays the proofs with Lean and Nanoda. See the [proof guide](msw-power-sums/lean/README.md).

The [CKW workflow](https://github.com/HenryWu0728/math/actions/workflows/ckw-lean.yml) verifies the regular-sequence criterion, [the local obstruction](ckw-power-sums/lean/CKW/Theorem12.lean#L76), both sharp valuation bounds and the finite test for the optimum. It derives the two Section 8 statements from the later MSW classification. Lean and Nanoda check all 19 exported declarations. See the [proof and reproduction guide](ckw-power-sums/lean/README.md).

The first workflow builds the PDFs, checks links and hashes, runs TypeBound Lean and verifies the original certificates. The project workflows run when their project files or workflows change. Each can also be started manually. Lean checks the linked formal statements. Numerical checks cover only the stated calculations.

<a id="check-the-mathematical-evidence"></a>

[Run the checks locally](GUIDE.md#check-the-mathematical-evidence) · [File hashes](SHA256SUMS)

### Rebuild a manuscript

<details>
<summary>Build any PDF with pdfLaTeX</summary>

Each paper and the supplement have separate TeX files with embedded bibliographies. Keep [genus8.pdf](type-bound/figures/genus8.pdf) in `type-bound/figures/` and [runs.pdf](trace-index/runs.pdf) beside `trace-index.tex`. The other documents need no external figures.

With pdfLaTeX installed, set `source` to the path of any TeX file and run the following in Bash. Three passes resolve cross-references. The output goes to a temporary directory.

~~~sh
source=type-bound/type-bound.tex
paper=$(basename "$source" .tex)
out=$(mktemp -d)
(
  set -e
  cd "$(dirname "$source")"
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" "$paper.tex"
  done
  echo "$out/$paper.pdf"
)
~~~

The public PDFs were built with TeX Live 2026. TeX versions, fonts and timestamps can change the PDF bytes. To check the distributed files, run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.

</details>

## Version history

<details>
<summary>Manuscript revisions and earlier editions</summary>

- [27 December 2026 · MSW Corollary 6.3](msw-power-sums/lean/MSW/Corollary63.lean) adds standalone proofs of both lifting obstructions at three and computes the common tangent line of the reductions.
- [27 December 2026 · CKW Theorem 1.2](ckw-power-sums/lean/CKW/Theorem12.lean) gives a standalone proof of the local obstruction in both valuation and multiplicity form.
- [27 December 2026 · CKW Sections 7–8](ckw-power-sums/lean/README.md) adds Lean proofs of the exact optimum and its sharpness, Theorem 8.1 and Proposition 8.3. The Section 8 proofs use the later MSW classification.
- [27 December 2026 · Generic degree and stabilization](msw-power-sums/lean/MSW.lean#L114) adds the Lean proofs of MSW Theorems 7.1 and 7.2. Both conclusions hold on the same nonempty Zariski open set.
- [27 December 2026 · Common zeros of three power sums](msw-power-sums/lean/README.md) adds a Lean proof of Theorem 1.2. The [sharpness example](msw-power-sums/lean/MSW/SignedSharp.lean) has exactly two integer zero indices, $1$ and $11$.
- [26 December 2026 · Common zeros of three power sums](msw-power-sums/README.md) classifies all common projective zeros for primitive triples of degrees, proving Melánová–Sturmfels–Winter Conjecture 12. The paper also gives a sharp bound for integer indices and corrects the global index in the generic degree formula of Conjecture 14.
- [17 December 2026 · Regular sequences of three power sums](ckw-power-sums/README.md) is now a 16-page preprint. Sections 7 and 8 add an exact bound for each triple with distinct degree valuations and restrictions on common projective zeros. The [earlier edition](https://github.com/HenryWu0728/math/blob/573a6b3334cfbee8eedb51e7ca2e6b75f90e60fc/ckw-power-sums/three-power-sums.pdf) remains available. The [Lean formalization](ckw-power-sums/lean/README.md) proves both formulations of the conjecture and [Theorem 6.1](ckw-power-sums/lean/CKW.lean#L36-L48), including equality for every spacing.
- [16 December 2026 · Integral Pythagoras number three](integral-pythagoras/README.md) adds three papers on completions above two, a technical note on determinant ideals, a conditional note on differentials, all five TeX sources, calculations and a [guide to the results](integral-pythagoras/RESULTS.md). The [earlier edition](https://github.com/HenryWu0728/math/tree/4bd8941752cd516f8a72265b300cf2ec682f3baf/integral-pythagoras) remains available.
- [16 December 2026 · Embedding dimension and type](type-bound/README.md) expands the reflection and residue arguments, adds a planar example, explains the four-generator count and maps the results to Lean declarations. The [previous PDF](https://github.com/HenryWu0728/math/blob/1990e5a71a95fd5e2e6bc3ce363d294bb829128f/type-bound/type-bound.pdf) remains available.
- [15 December 2026 · Integral Pythagoras numbers and root discriminants](https://github.com/HenryWu0728/math/tree/55571ea05d26bb383c7a8b1ac0ac666e4a747150/integral-pythagoras) includes the working paper, supplement, both LaTeX sources and the exact checks.
- [14 December 2026 · A polylogarithmic bound for convex Wigner integrals in four dimensions](https://github.com/HenryWu0728/math/blob/5b03917d43fa4401ce82fe9d5a4d720d16990020/flandrin-wigner/flandrin-wigner.pdf) treats Question 11.4 of Bennett, Gutiérrez, Nakamura and Oliveira in spatial dimension two.
- [14 December 2026 · Picard groups of surfaces through a multiple curve](https://github.com/HenryWu0728/math/blob/9a4fc052be5530ed7a331c2d5a76849142246ada/multiple-curve/multiple-curve.pdf) gives a proof of Brevik–Nollet Conjecture 5.1 with an explicit degree bound.
- [14 December 2026 · Revised PDFs](https://github.com/HenryWu0728/math/commit/c184f550eaade28f3006e3bd83c6f231d178ce8f) identify the project initiator and describe AI use in both projects. The mathematical content is unchanged.
- [14 December 2026 · First public version](https://github.com/HenryWu0728/math/tree/c109c786f7ecffc4635a600c9f325753950165cb) includes both manuscripts, the Lean proof, the census certificates and the checker.

</details>
