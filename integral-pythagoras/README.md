# Integral Pythagoras number three

Working papers · 15–16 December 2026 · Research project initiated by Zhuoheng Wu, Wuhan University

**Are there infinitely many pairwise nonisomorphic finite totally real number fields $K$ with $P(\mathcal O_K)=3$?** This is [Question (5) of Daans, Gajović, Man and Yatsyna, §4](https://arxiv.org/pdf/2502.11222#page=9). The unrestricted question remains unresolved here. We use the full ring of integers. The condition says that every sum of four integral squares can be written as a sum of three. It can then be applied repeatedly.

**The strongest finiteness results** cover all fields unramified at two, fields where a specified dyadic ideal contains an element of small absolute norm, and fields where the share of the degree in dyadic completions of degree greater than two is sufficiently small. There are also two criteria for small ramification that require no bound on the ideal class order. The first paper gives an absolute root discriminant bound without any dyadic restriction.

[Guide to the results and remaining cases](RESULTS.md) · [Proof dependencies](#how-to-read-the-papers) · [Reproduction](#reproduction) · [Earlier edition](https://github.com/HenryWu0728/math/tree/4bd8941752cd516f8a72265b300cf2ec682f3baf/integral-pythagoras)

## Papers and supporting files

| Document | PDF | Source | Finite checks |
| --- | --- | --- | --- |
| Integral Pythagoras numbers and root discriminants | [12 pages](integral-pythagoras.pdf) | [TeX](integral-pythagoras.tex) | [Programs](checks/) · [Output](verification-output.txt) |
| Supplementary proofs to the first paper | [33 pages](integral-pythagoras-supplement.pdf) | [TeX](integral-pythagoras-supplement.tex) | [Runner](verify.py) shared with the first paper |
| Finiteness for integral Pythagoras number three at unramified two | [23 pages](dyadic-finiteness.pdf) | [TeX](dyadic-finiteness.tex) | [Programs](dyadic/) · [Output](dyadic/verification-output.txt) |
| Integral Pythagoras number three and quadratic completions over two | [13 pages](quadratic-dyadic.pdf) | [TeX](quadratic-dyadic.tex) | [Programs](quadratic/) · [Output](quadratic/verification-output.txt) |
| Further restrictions at two for integral Pythagoras number three | [28 pages](further-restrictions.pdf) | [TeX](further-restrictions.tex) | [Programs](further/) · [Output](further/verification-output.txt) |
| Technical note · Determinant ideals and tables of three squares | [4 pages](determinant-ideals.pdf) | [TeX](determinant-ideals.tex) | Written proof |
| **Conditional note** · Short lists of algebraic integers and the different | [4 pages](short-differentials.pdf) | [TeX](short-differentials.tex) | [Programs](spectral/) · [Output](spectral/verification-output.txt) |

## How to read the papers

1. **Root discriminants.** Sections 2–6 prove Theorem A. Section 7 treats subfields of bounded derived length. Theorem C and Part I of the supplement address infinite extensions and give a negative answer to Question (3) on infinite real cyclotomic fields. Part II proves the uniform curve estimate and Theorem D. Section S12 treats additive generators and dyadic embeddings.
2. **Unramified two and small elements of a dyadic ideal.** Theorems A and B use the root discriminant bound. Section 2 explains the fractional ideals, Sections 3–7 prove finiteness, and Section 8 gives a shorter argument at unramified two when the field does not contain $\sqrt5$. The appendices give the determinant estimates and numerical certificates.
3. **Quadratic completions.** This proof can be read independently of the unramified paper once the root discriminant bound is available. Section 2 proves the explicit 98% structural theorem. Sections 3–7 prove a qualitative finiteness theorem. The two thresholds have different meanings.
4. **Further restrictions.** Sections 2 and 4–6 treat small ramification without an ideal class hypothesis. Section 3 proves the explicit exclusion of an unramified quartic place. Proposition 5.1 gives a translated ball of squared radius strictly below three. The paper uses specified results of the preceding papers and Parts I–II of the supplement. The appendices treat rational functions on products in characteristic two.
5. **Determinant ideals.** Theorem A applies to mixed differences in arbitrary fractional ideals. Theorem B uses the real simplex estimates from Section S15 of the supplement to restrict the possible ranks and algebraic dependencies of tables. It makes explicit position assumptions.
6. **Conditional note.** This applies an [external spectral height comparison](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L663-L1253) to the differentials of short integers. It assumes the comparison and local pivot estimates. None of the other papers depends on this note.

The finite determinant reformulation and sharpened $1/8$ bound in Part III of the original supplement remain provisional. No finiteness theorem uses Part III. The technical note uses only the real estimates of Section S15. The $1/8$ bound does not apply to Theorem D.

## Reproduction

From this folder use Python 3.9 or later with assertions enabled. The first two commands additionally require a C++17 compiler supporting `__int128` and `-ftrapv`. Set `CXX` to the compiler executable if needed. The examples were tested with Python 3.9.6 and Apple Clang 21.0.0. No third-party Python packages are required.

~~~sh
python3 -B verify.py
python3 -B dyadic/verify.py --suite both
python3 -B quadratic/verify.py --suite both
python3 -B further/verify.py --suite both
python3 -B spectral/computations/spectral_certificate.py
python3 -B spectral/verification/spectral_crosscheck.py
~~~

The original runner checks six Python programs and one C++ certificate. Each runner with a `--suite` option accepts `primary`, `independent` or `both`. The default is `primary`. The two implementations share some data and check the indicated finite inequalities and residue tables. The dyadic C++ checks are the longest. The spectral output file records both commands in order. These calculations do not check the complete proofs or the external spectral input.

The [repository workflow](../.github/workflows/verify.yml) builds the TeX sources, checks the file manifest and reruns the original seven certificates. The [additional workflow](../.github/workflows/pythagoras.yml) runs the dyadic, quadratic, further and spectral checks in separate jobs. Each job runs both implementations. To verify distributed files before rebuilding, run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS from the [repository root](../). The [manifest](../SHA256SUMS) includes the guides, PDFs, sources, data and verification files.

To build the seven PDFs with TeX Live 2026 and pdfLaTeX from this folder, run the following in a shell. PDF hashes may vary with the fonts and TeX distribution.

~~~sh
export TZ=UTC FORCE_SOURCE_DATE=1
for paper in integral-pythagoras integral-pythagoras-supplement dyadic-finiteness \
             quadratic-dyadic further-restrictions determinant-ideals short-differentials
do
  case "$paper" in
    integral-pythagoras*|dyadic-finiteness) export SOURCE_DATE_EPOCH=1797292800 ;;
    *) export SOURCE_DATE_EPOCH=1797379200 ;;
  esac
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$paper.tex" || exit 1
  done
done
~~~

## Disclosure

OpenAI Codex contributed substantially to the mathematical arguments, proofs, writing and code. Separate Codex instances conducted internal reviews and implemented cross-checks. These are working papers without human peer review or formal verification. No claim of priority is made.
