# Research guide

[Project directory](README.md#manuscript-directory) · [Research summaries](#research-summaries) · [Local checks](#reproduction-and-verification) · [Version history](README.md#version-history)

## Review status

Zhuoheng Wu initiated these projects. OpenAI Codex contributed substantially to the mathematical arguments, writing, software and formalization. Separate Codex sessions reviewed the arguments internally. **None of the manuscripts has undergone external peer review.** No claim of priority is made.

The summaries describe the manuscripts’ claims. The [MSW guide](msw-power-sums/lean/README.md), [CKW guide](ckw-power-sums/lean/VERIFICATION.md), [Type Bound guide](type-bound/README.md#verification-scope) and [Trace Index guide](trace-index/lean/VERIFICATION.md) specify which statements Lean checks. The finite checks cover specific calculations or examples. The Wigner and Picard group arguments use no computer calculations.

## Manuscript directory

Select a problem for its proof guide and verification details, or a title for the PDF.

| Problem and guide | Manuscript (PDF) | Source | Verification scope |
| --- | --- | --- | --- |
| [Melánová–Sturmfels–Winter 12](msw-power-sums/README.md) | [Common zeros of three power sums](msw-power-sums/common-zeros.pdf) | [TeX](msw-power-sums/common-zeros.tex) · [ZIP](msw-power-sums/msw-hexagon-source.zip) | [Lean 4 proofs of Theorems 1.1, 1.2, 7.1 and 7.2](msw-power-sums/lean/MSW.lean) · [Corollary 6.3](msw-power-sums/lean/MSW/Corollary63.lean) and [exact checks](msw-power-sums/README.md#reproduction) |
| [Conca–Krattenthaler–Watanabe 2.10](ckw-power-sums/README.md) | [Regular sequences of three power sums](ckw-power-sums/three-power-sums.pdf) | [TeX](ckw-power-sums/three-power-sums.tex) · [ZIP](ckw-power-sums/ckw-hexagon-source.zip) | [Lean 4 proofs of Theorems 1.1, 1.2, 6.1 and 7.1](ckw-power-sums/lean/CKW.lean) · [Theorem 8.1 and Proposition 8.3](ckw-power-sums/lean/SectionEight.lean) and [exact checks](ckw-power-sums/computations/README.md) |
| [Daans–Gajović–Man–Yatsyna §4 (3), (5)](integral-pythagoras/README.md) | [Integral Pythagoras numbers and root discriminants](integral-pythagoras/integral-pythagoras.pdf) · [Supplement](integral-pythagoras/integral-pythagoras-supplement.pdf) | [Paper](integral-pythagoras/integral-pythagoras.tex) · [Supplement](integral-pythagoras/integral-pythagoras-supplement.tex) | Written proof + [7 finite checks](integral-pythagoras/verify.py) |
| [Question (5) · Dyadic results](integral-pythagoras/RESULTS.md) | [Unramified two](integral-pythagoras/dyadic-finiteness.pdf) · [Quadratic completions](integral-pythagoras/quadratic-dyadic.pdf) · [Further restrictions](integral-pythagoras/further-restrictions.pdf) | [TeX and data](integral-pythagoras/README.md#papers-and-supporting-files) | [Proofs and exact checks](integral-pythagoras/README.md#reproduction) |
| [Mixed differences](integral-pythagoras/RESULTS.md#other-results) | [Determinant ideals and tables of three squares](integral-pythagoras/determinant-ideals.pdf) | [TeX](integral-pythagoras/determinant-ideals.tex) | Written proof · Rank and position hypotheses |
| [Conditional application](integral-pythagoras/RESULTS.md#other-results) | [Short lists of algebraic integers and the different](integral-pythagoras/short-differentials.pdf) | [TeX](integral-pythagoras/short-differentials.tex) | [Arithmetic checks](integral-pythagoras/spectral/) · External spectral hypothesis |
| [Bennett–Gutiérrez–Nakamura–Oliveira 11.4](flandrin-wigner/README.md) | [A polylogarithmic bound for convex Wigner integrals in four dimensions](flandrin-wigner/flandrin-wigner.pdf) | [TeX](flandrin-wigner/flandrin-wigner.tex) | Written proof · Direction count in §4 |
| [Brevik–Nollet 5.1](multiple-curve/README.md) | [Picard groups of surfaces through a multiple curve](multiple-curve/multiple-curve.pdf) | [TeX](multiple-curve/multiple-curve.tex) | Written proof · Rank and index in §§2–4 |
| [Bhardwaj–Cisto 3.5](type-bound/README.md) | [Embedding dimension and type of Frobenius generalized numerical semigroups](type-bound/type-bound.pdf) | [TeX](type-bound/type-bound.tex) · [Figure 2](type-bound/figures/genus8.pdf) | [Lean 4](type-bound/TypeBound.lean) · Conjecture, sharp bounds and selected classification results |
| [Hoang–Matsuoka 4.7](trace-index/README.md) | [Canonical powers one step below the extremal trace index](trace-index/trace-index.pdf) | [TeX](trace-index/trace-index.tex) · [Figure](trace-index/runs.pdf) | [Lean 4](trace-index/lean/) · Type, four families and canonical powers · [174 examples checked in Python](trace-index/README.md#census-certificates) |

## Research summaries

### Common zeros of three power sums

**Project** [Common zeros](msw-power-sums/README.md) · [Melánová, Sturmfels and Winter, Conjecture 12](https://arxiv.org/pdf/2106.13981#page=6)

For three distinct positive degrees of gcd one, **Theorem 1.1** classifies the common projective zeros. The three permutations of $[1:-1:0]$ occur exactly when all degrees are odd. The two orderings of the primitive cube roots with the third coordinate fixed at $1$ occur exactly when no degree is divisible by three. There are no other points. [Lean checks both directions](msw-power-sums/lean/Check.lean) of Theorem 1.1.

**Theorem 1.2** allows integer indices of either sign. For nonzero $X,Y,Z$, if at least one coordinate ratio is not a root of unity, at most two integers $n$ satisfy $X^n+Y^n+Z^n=0$. The roots of $T^3+T-1$ attain this bound at $1,11$. [Lean verifies the bound and the exact zero set](msw-power-sums/lean/MSW.lean). The proof bounds the number of exceptional points at the prime two and then uses Galois invariance to exclude them. **[Corollary 6.3](msw-power-sums/lean/MSW/Corollary63.lean#L134)** answers Questions 8.2 and 8.4 of the [earlier CKW paper](ckw-power-sums/three-power-sums.pdf).

**Theorems 7.1 and 7.2** compute the generic number of ordered solutions and distinguish the local multiplicity at a cube-root point from the global ideal-quotient index in [Conjecture 14](https://arxiv.org/pdf/2106.13981#page=7). [Lean verifies both results](msw-power-sums/lean/MSW.lean#L114) on a common nonempty Zariski open set. For degrees $(1,5,7)$ the generic number is 18 and the two indices are 1 and 5. The global index in the original formula would give 10.

### Regular sequences of three power sums

**Project** [Three power sums](ckw-power-sums/README.md) · [Conca, Krattenthaler and Watanabe, Conjecture 2.10](https://arxiv.org/pdf/0801.2662#page=6)

For $0<a<b<c$ with $\gcd(a,b,c)=1$, put $p_n=X^n+Y^n+Z^n$. **Theorem 1.1** proves that $p_a,p_b,p_c$ form a regular sequence over $\mathbb C$ exactly when $6\mid abc$.

**[Theorem 1.2](ckw-power-sums/lean/CKW/Theorem12.lean#L76)** gives the local obstruction. The [standalone test](ckw-power-sums/lean/CheckLocal.lean) checks both the valuation and multiplicity formulations. For fixed $3$-adic units $x,y$, three distinct positive indices at which $1+x^n+y^n=0$ must have the same $3$-adic valuation. **Theorem 6.1** gives a sharp bound for approximate zeros. The proof uses no finite search. [Lean verifies Theorem 1.1](ckw-power-sums/lean/CKW.lean), including the equivalent common-zero criterion, and [Theorem 6.1](ckw-power-sums/lean/CKW.lean#L36-L48), including [both equality constructions](ckw-power-sums/lean/CKW/Sharpness.lean#L34-L88).

**Theorem 7.1** gives a finite residue test for the optimal bound for each triple with pairwise distinct degree valuations. If the two largest valuations differ by $r$, the sharp uniform bound is $1+3^{-r-1}$. **Theorem 8.1 and Proposition 8.3** restrict possible exceptions to the projective classification of Melánová, Sturmfels and Winter. Lean proves the [finite maximum and sharpness for every pair of gaps](ckw-power-sums/lean/CKW.lean#L52). The [Section 8 formalization](ckw-power-sums/lean/SectionEight.lean) uses the later MSW classification to prove both statements, including the stronger conclusions without the valuation pattern or residue coincidence.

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

**Common zeros of three power sums.** Follow the [Lean instructions](msw-power-sums/lean/README.md) to verify Conjecture 12, Theorem 1.2 with sharpness, Corollary 6.3 and both theorems of Section 7 with Lean and Nanoda. Run `python3 -B msw-power-sums/verify.py` with Python 3.9 or later to check the recurrence tables and the calculations in the appendices. The [reproduction guide](msw-power-sums/README.md#reproduction) includes four supplementary checks.

**Regular sequences of three power sums.** Follow the [Lean instructions](ckw-power-sums/lean/README.md) to build the proof and replay its declarations. The [verification record](ckw-power-sums/lean/VERIFICATION.md) documents the independent Nanoda check. The [reproduction guide](ckw-power-sums/computations/README.md) covers the local calculations, two direct checks modulo 9 in Sections 6–7 and elimination modulo auxiliary primes for all eligible triples up to maximum degree 100.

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

For PDF builds, see [Rebuild a manuscript](README.md#rebuild-a-manuscript).
