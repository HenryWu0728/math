# Integral Pythagoras numbers and root discriminants

Working paper · 15 December 2026 · Research project initiated by Zhuoheng Wu, Wuhan University.

The paper presents the main results. The supplement contains the longer proofs and exact verification details.

| Document | PDF | LaTeX source |
| --- | --- | --- |
| Working paper | [12 pages](integral-pythagoras.pdf) | [Paper source](integral-pythagoras.tex) |
| Supplement | [33 pages](integral-pythagoras-supplement.pdf) | [Supplement source](integral-pythagoras-supplement.tex) |

The motivating questions come from [Daans, Gajović, Man and Yatsyna, §4](https://arxiv.org/pdf/2502.11222#page=9). The paper gives necessary conditions and finiteness results for Question (5). The unrestricted case remains open. Theorem C(ii) gives a negative answer to Question (3) on infinite real cyclotomic fields. The full ring of integers and finite sums of integral squares are used throughout.

| Result | Proof location |
| --- | --- |
| A. Absolute root discriminant bound | Paper §§2–6 |
| B. Finiteness for bounded derived length | Paper §7 |
| C. Infinite extensions | Paper §6 and supplement §§S1–S6 |
| D. Short integers and small primes under extra hypotheses | Supplement §§S7–S11 |
| Proposition 8.1. Points on curves | Supplement §S7 |
| Generators and dyadic completions | Supplement §S12 |
| Further work on tables of representations | Supplement §§S13–S15 |

The finite determinant reformulation in Part III and its sharpened 1/8 bound are provisional. No main theorem uses that part. The 1/8 bound does not apply to Theorem D.

## Reproduction

From this folder, run the following with Python 3.9 or later and a C++17 compiler supporting `__int128` and `-ftrapv`. Set `CXX` to the compiler executable if necessary. Leave assertions enabled.

```sh
python3 -B verify.py
```

The [verification script](verify.py) runs the [six Python checks and one C++ certificate](checks/). The included [sample output](verification-output.txt) was obtained with Python 3.9.6 and Apple Clang 21.0.0. These checks use integer or rational arithmetic and concern the specified inequalities and finite residue tables. They do not certify the whole argument.

To reproduce the PDFs with the same environment, use TeX Live 2026 and pdfLaTeX.

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1797292800 FORCE_SOURCE_DATE=1
for paper in integral-pythagoras integral-pythagoras-supplement
do
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$paper.tex" || exit 1
  done
done
```

To verify the distributed files before rebuilding, run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS from the [repository root](../). The [manifest](../SHA256SUMS) covers both PDFs, both sources and the verification files. PDF hashes may differ across TeX distributions.

## Disclosure

OpenAI Codex contributed substantially to the mathematical arguments, proofs, writing and code. A separate Codex instance conducted internal reviews. This working paper has not undergone human peer review. No claim of priority is made.
