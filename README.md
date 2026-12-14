# Mathematics

Two research manuscripts on numerical semigroups and their rings, dated 12 December 2026. Each studies how the number of minimal generators constrains the type.

## Embedding dimension and type of Frobenius generalized numerical semigroups

[Manuscript](type-bound/type-bound.pdf) · [Lean proof](type-bound/TypeBound.lean) · [Bhardwaj and Cisto, Conjecture 3.5](https://arxiv.org/pdf/2505.11091#page=11)

Let $S\subseteq\mathbb N^d$ be an almost symmetric generalized numerical semigroup with $2d+2$ minimal generators. How large can its type be?

The sharp upper bounds are **3, 2 and 1** in dimensions 1, 2 and 3, respectively. No such semigroup exists for $d\ge 4$. The one-dimensional bound is due to [Moscariello](https://arxiv.org/abs/1507.05949). In higher dimensions a stronger result classifies the possible pairs of embedding dimension and type up to $3d$ for all generalized numerical semigroups with a unique coordinatewise maximal gap.

Corollary 1.2 gives the conjecture. The Lean file includes the bound and sharpness witnesses. Run with Lean 4.19.0 and its standard library.

~~~sh
lean -t0 -j1 -DwarningAsError=true type-bound/TypeBound.lean
~~~

## Canonical powers one step below the extremal trace index

[Manuscript](trace-index/trace-index.pdf) · [Certificates](trace-index/census-certificates.json) · [Checker](trace-index/verify_certificates.py) · [Hoang and Matsuoka, Conjecture 4.7](https://arxiv.org/html/2610.05150v1#S4)

Let $R=k[[H]]$ be a numerical semigroup ring over any field, with embedding dimension $v$, maximal ideal $\mathfrak m$ and canonical fractional ideal $K$. How long does the trace of $K^j$ contain $\mathfrak m$? Write $\sigma(R)$ for the supremum of the nonnegative integers $j$ with this property.

When $v\ge 4$ and $\sigma(R)=v-2$, the manuscript classifies the semigroups into **four families**. The type is two or three. It is three exactly when $K^{v-2}\cong_R\mathfrak m$. In this case $\mathfrak m=t^eK^{v-2}$ for the normalized monomial canonical ideal $K$ of Section 1 and multiplicity $e$.

The general proof is in Sections 2–4. The following Python 3.9+ command checks 174 individual examples from the census through genus 40. It does not establish exhaustiveness or prove the general statement.

~~~sh
python3 -B trace-index/verify_certificates.py trace-index/census-certificates.json
~~~

## Review status

OpenAI Codex assisted with the manuscripts, software and formalization. Separate Codex instances reviewed the arguments internally. The Lean verification covers the specified results in the first manuscript. Neither manuscript has undergone external peer review. No claim of priority is made.
