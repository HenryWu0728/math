# Mathematics

[![LaTeX builds, TypeBound Lean, certificates and files](https://github.com/HenryWu0728/math/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/verify.yml)

Five research projects on algebraic number theory, harmonic analysis, algebraic geometry and numerical semigroups.

[Manuscript directory](#manuscript-directory) · [Research summaries](#research-summaries) · [Reproduction and verification](#reproduction-and-verification) · [Version history](#version-history)

## Review status

Zhuoheng Wu initiated these projects. OpenAI Codex contributed substantially to the mathematical arguments, writing, software and formalization. Separate Codex sessions reviewed the arguments internally. **None of the manuscripts has undergone external peer review.** No claim of priority is made.

The summaries describe the manuscripts’ claims. The [Type Bound guide](type-bound/README.md#verification-scope) and [Trace Index guide](trace-index/lean/VERIFICATION.md) specify which statements Lean checks. The finite checks cover specific calculations or examples. The Wigner and Picard group arguments use no computer calculations.

## Manuscript directory

Select a problem for its proof guide and verification details, or a title for the PDF.

| Problem and guide | Manuscript (PDF) | Source | Verification scope |
| --- | --- | --- | --- |
| [Daans–Gajović–Man–Yatsyna §4 (3), (5)](integral-pythagoras/README.md) | [Integral Pythagoras numbers and root discriminants](integral-pythagoras/integral-pythagoras.pdf) · [Supplement](integral-pythagoras/integral-pythagoras-supplement.pdf) | [Paper](integral-pythagoras/integral-pythagoras.tex) · [Supplement](integral-pythagoras/integral-pythagoras-supplement.tex) | Written proof + [7 finite checks](integral-pythagoras/verify.py) |
| [Question (5) · Dyadic results](integral-pythagoras/RESULTS.md) | [Unramified two](integral-pythagoras/dyadic-finiteness.pdf) · [Quadratic completions](integral-pythagoras/quadratic-dyadic.pdf) · [Further restrictions](integral-pythagoras/further-restrictions.pdf) | [TeX and data](integral-pythagoras/README.md#papers-and-supporting-files) | [Proofs and exact checks](integral-pythagoras/README.md#reproduction) |
| [Mixed differences](integral-pythagoras/RESULTS.md#other-results) | [Determinant ideals and tables of three squares](integral-pythagoras/determinant-ideals.pdf) | [TeX](integral-pythagoras/determinant-ideals.tex) | Written proof · Rank and position hypotheses |
| [Conditional application](integral-pythagoras/RESULTS.md#other-results) | [Short lists of algebraic integers and the different](integral-pythagoras/short-differentials.pdf) | [TeX](integral-pythagoras/short-differentials.tex) | [Arithmetic checks](integral-pythagoras/spectral/) · External spectral hypothesis |
| [Bennett–Gutiérrez–Nakamura–Oliveira 11.4](flandrin-wigner/README.md) | [A polylogarithmic bound for convex Wigner integrals in four dimensions](flandrin-wigner/flandrin-wigner.pdf) | [TeX](flandrin-wigner/flandrin-wigner.tex) | Written proof · Direction count in §4 |
| [Brevik–Nollet 5.1](multiple-curve/README.md) | [Picard groups of surfaces through a multiple curve](multiple-curve/multiple-curve.pdf) | [TeX](multiple-curve/multiple-curve.tex) | Written proof · Rank and index in §§2–4 |
| [Bhardwaj–Cisto 3.5](type-bound/README.md) | [Embedding dimension and type of Frobenius generalized numerical semigroups](type-bound/type-bound.pdf) | [TeX](type-bound/type-bound.tex) · [Figure 2](type-bound/figures/genus8.pdf) | [Lean 4](type-bound/TypeBound.lean) · Conjecture, sharp bounds and selected classification results |
| [Hoang–Matsuoka 4.7](trace-index/README.md) | [Canonical powers one step below the extremal trace index](trace-index/trace-index.pdf) | [TeX](trace-index/trace-index.tex) · [Figure](trace-index/runs.pdf) | [Lean 4](trace-index/lean/) · Type, four families and canonical powers · [174 examples checked in Python](trace-index/README.md#census-certificates) |

## Research summaries

### Integral Pythagoras numbers and root discriminants

**Project** [`integral-pythagoras/`](integral-pythagoras/) · [Daans, Gajović, Man and Yatsyna, §4, Questions (3) and (5)](https://arxiv.org/pdf/2502.11222#page=9)

Are there infinitely many pairwise non-isomorphic totally real number fields $K$ with $P(\mathcal O_K)=3$? Here $P$ measures how many integral squares suffice to represent every sum of integral squares. **Question (5) remains open.**

**Theorem A** gives an absolute constant $D_0$ such that

$$
P(\mathcal O_K)\le 3 \quad\Longrightarrow\quad |\mathrm{disc}(K)|^{1/[K:\mathbb Q]}\le D_0.
$$

**Theorem B** gives finiteness for fixed bounds on both $[K:E]$ and the derived length of the solvable Galois group of the normal closure of $E/\mathbb Q$, where $E$ may be any subfield of $K$. **Theorem C(ii)** answers Question (3) negatively. Every infinite totally real algebraic extension of $\mathbb Q$ of finite degree over its maximal abelian subfield has infinite integral Pythagoras number.

The [supplement](integral-pythagoras/integral-pythagoras-supplement.pdf) contains the proof of Theorem C(ii) and the local results of Theorem D. The provisional results in Part III are independent of the finiteness theorems. The [reproduction guide](integral-pythagoras/README.md) explains the scope of the original seven finite checks.

Only finitely many such fields are [unramified at two](integral-pythagoras/dyadic-finiteness.pdf). The same paper gives a criterion in terms of a dyadic ideal class. A [separate finiteness theorem for quadratic completions](integral-pythagoras/quadratic-dyadic.pdf) allows ramification at every place above two, provided the share of the degree in completions of degree greater than two is sufficiently small. [Further restrictions](integral-pythagoras/further-restrictions.pdf) gives two finiteness criteria at small ramification without an ideal class condition and excludes an unramified quartic place when ramified places above two account for at most one seventh of the degree.

The [guide to the results](integral-pythagoras/RESULTS.md) describes the remaining cases. The separate [conditional note on differentials](integral-pythagoras/short-differentials.pdf) assumes an external spectral height comparison. None of the finiteness theorems uses this assumption.

### A polylogarithmic bound for convex Wigner integrals in four dimensions

**Project** [`flandrin-wigner/`](flandrin-wigner/) · [Bennett, Gutiérrez, Nakamura and Oliveira, Question 11.4](https://doi.org/10.1017/fms.2025.10127)

How fast can the integral of a Wigner distribution over a convex body grow with its volume? **Theorem 1.1** and density give the following bound for every convex body $K\subset\mathbb R^4$ and $f\in L^2(\mathbb R^2)$.

$$
\left|\int_K W_f(x,\xi)\thinspace dx\thinspace d\xi\right|
\le C\log^6(2+|K|)\thinspace \Vert f\Vert_2^2.
$$

The absolute value is taken after integration. This gives a loss of $(1+|K|)^\varepsilon$ for every $\varepsilon>0$ in spatial dimension two.

Section 2 reduces the problem to a one-dimensional Weyl operator with a convex phase. Lemma 4.1 counts directions using cyclic monotonicity and variation along lines. Sections 5–6 apply the resulting Bessel estimate to both sides of the operator.

### Picard groups of surfaces through a multiple curve

**Project** [`multiple-curve/`](multiple-curve/) · [Brevik and Nollet, Conjecture 5.1](https://doi.org/10.1017/nmj.2026.10139)

Let $C=V(f,g)$ be a smooth complete intersection curve in $\mathbb P^3_{\mathbb C}$, and fix integers $r,s\ge 2$. Which line bundles occur on a very general surface $Y$ of degree $d$ containing $Z=V(f^r,g^s)$?

**Theorem 1.1** shows that for $d\ge\max(r\deg f,s\deg g)+3$, the scheme $Z$ is Cartier on $Y$ and

$$
\mathrm{Pic}(Y)=\mathbb Z[\mathcal O_Y(1)]\oplus\mathbb Z[\mathcal O_Y(Z)].
$$

Section 2 proves independence modulo every prime. Sections 3–4 bound the rank using the normalized blowup. Section 5 gives a separate proof for equal powers on a line. For $Z=V(x^2,y^2)$ and even $d\ge 6$, a nontrivial line bundle of order two on the exceptional curve rules out index two.

### Embedding dimension and type of Frobenius generalized numerical semigroups

**Project** [`type-bound/`](type-bound/) · [Bhardwaj and Cisto, Conjecture 3.5](https://arxiv.org/pdf/2505.11091#page=11)

Let $S\subseteq\mathbb N^d$ be an almost symmetric generalized numerical semigroup with $2d+2$ minimal generators. How large can its type be?

The sharp upper bounds are **3, 2 and 1** in dimensions 1, 2 and 3, respectively. No such semigroup exists for $d\ge 4$. The one-dimensional bound is due to [Moscariello](https://arxiv.org/abs/1507.05949). In higher dimensions a stronger result classifies the possible pairs of embedding dimension and type up to $3d$ for all generalized numerical semigroups with a unique coordinatewise maximal gap.

Corollary 1.2 addresses the conjecture. Compare it with [the formal statement](type-bound/TypeBound.lean#L2523-L2526) and [the sharpness witnesses](type-bound/TypeBound.lean#L3586-L3591).

### Canonical powers one step below the extremal trace index

**Project** [`trace-index/`](trace-index/) · [Hoang and Matsuoka, Conjecture 4.7](https://arxiv.org/html/2610.05150v1#S4)

Let $R=k[[H]]$ be a numerical semigroup ring over any field, with embedding dimension $v$, maximal ideal $\mathfrak m$ and canonical fractional ideal $K$. How long does the trace of $K^j$ contain $\mathfrak m$? Write $\sigma(R)$ for the supremum of the nonnegative integers $j$ with this property.

When $v\ge 4$ and $\sigma(R)=v-2$, the manuscript classifies the semigroups into **four families**. The type is two or three. It is three exactly when $K^{v-2}\cong_R\mathfrak m$. In this case $\mathfrak m=t^eK^{v-2}$ for the normalized monomial canonical ideal $K$ of Section 1 and multiplicity $e$.

Theorem 1.1 states the result. Sections 2–4 establish the classification, and [§5 completes the proof of Theorem 1.1](trace-index/trace-index.tex#L766-L773). The Lean development proves [the type and isomorphism criterion](trace-index/lean/Rank.lean#L143) and [both directions of the classification](trace-index/lean/RingClassification.lean#L19) for the normalized monomial canonical ideal. The Python checker separately verifies 174 examples from the census through genus 40.

## Reproduction and verification

Run the commands from the repository root. [SHA256SUMS](SHA256SUMS) covers the manuscripts, sources, figures and verification files.

### Check the mathematical evidence

To check the **integral Pythagoras numbers** project, use Python 3.9+ and a C++17 compiler supporting `__int128` and `-ftrapv`. The [reproduction guide](integral-pythagoras/README.md#reproduction) links the sample outputs, input data and separate implementations. The final two commands check numerical inequalities in the conditional note.

~~~sh
python3 -B integral-pythagoras/verify.py
python3 -B integral-pythagoras/dyadic/verify.py --suite both
python3 -B integral-pythagoras/quadratic/verify.py --suite both
python3 -B integral-pythagoras/further/verify.py --suite both
python3 -B integral-pythagoras/spectral/computations/spectral_certificate.py
python3 -B integral-pythagoras/spectral/verification/spectral_crosscheck.py
~~~

**Type bound.** Use Lean 4.19.0 with its standard library. The file prints the axioms used by the main declarations.

~~~sh
lean -t0 -j1 -DwarningAsError=true type-bound/TypeBound.lean
~~~

**Trace index.** The [Lean project](trace-index/lean/README.md) includes a [theorem index](trace-index/lean/DECLARATIONS.md), [verification scope](trace-index/lean/VERIFICATION.md) and [Chinese guide](trace-index/lean/GUIDE-ZH.md). To check the full development locally with Git, elan and Python 3.9+, run

~~~sh
(
  cd trace-index/lean
  elan toolchain install leanprover/lean4:v4.13.0-rc3
  lake exe cache get
  python3 -B verify.py --single
)
~~~

The separate Python certificate check ends with `Verified 174 records.`

~~~sh
python3 -B trace-index/verify_certificates.py trace-index/census-certificates.json
~~~

### Rebuild a manuscript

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

The [workflow](.github/workflows/verify.yml) lists the Ubuntu packages and compiles all manuscript sources on pushes and pull requests. It also checks file hashes, local links, the original seven integral Pythagoras certificates, the TypeBound Lean proof and the 174 trace-index certificates. Compilation checks typesetting only.

## Version history

- [16 December 2026 · Integral Pythagoras number three](integral-pythagoras/README.md) adds three papers on completions above two, a technical note on determinant ideals, a conditional note on differentials, all five TeX sources, calculations and a [guide to the results](integral-pythagoras/RESULTS.md). The [earlier edition](https://github.com/HenryWu0728/math/tree/4bd8941752cd516f8a72265b300cf2ec682f3baf/integral-pythagoras) remains available.
- [16 December 2026 · Embedding dimension and type](type-bound/README.md) expands the reflection and residue arguments, adds a planar example, explains the four-generator count and maps the results to Lean declarations. The [previous PDF](https://github.com/HenryWu0728/math/blob/1990e5a71a95fd5e2e6bc3ce363d294bb829128f/type-bound/type-bound.pdf) remains available.
- [15 December 2026 · Integral Pythagoras numbers and root discriminants](https://github.com/HenryWu0728/math/tree/55571ea05d26bb383c7a8b1ac0ac666e4a747150/integral-pythagoras) includes the working paper, supplement, both LaTeX sources and the exact checks.
- [14 December 2026 · A polylogarithmic bound for convex Wigner integrals in four dimensions](https://github.com/HenryWu0728/math/blob/5b03917d43fa4401ce82fe9d5a4d720d16990020/flandrin-wigner/flandrin-wigner.pdf) treats Question 11.4 of Bennett, Gutiérrez, Nakamura and Oliveira in spatial dimension two.
- [14 December 2026 · Picard groups of surfaces through a multiple curve](https://github.com/HenryWu0728/math/blob/9a4fc052be5530ed7a331c2d5a76849142246ada/multiple-curve/multiple-curve.pdf) gives a proof of Brevik–Nollet Conjecture 5.1 with an explicit degree bound.
- [14 December 2026 · Revised PDFs](https://github.com/HenryWu0728/math/commit/c184f550eaade28f3006e3bd83c6f231d178ce8f) identify the project initiator and describe AI use in both projects. The mathematical content is unchanged.
- [14 December 2026 · First public version](https://github.com/HenryWu0728/math/tree/c109c786f7ecffc4635a600c9f325753950165cb) includes both manuscripts, the Lean proof, the census certificates and the checker.
