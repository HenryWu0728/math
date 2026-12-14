# Mathematics

Two research manuscripts on numerical semigroups and their rings, dated 12 December 2026. Each studies how the number of minimal generators constrains the type.

## Manuscript directory

| Conjecture | Manuscript | Verification files |
| --- | --- | --- |
| [Bhardwaj–Cisto 3.5](type-bound/) | [Embedding dimension and type of Frobenius generalized numerical semigroups](type-bound/type-bound.pdf) | [Lean 4.19.0 proof](type-bound/TypeBound.lean) |
| [Hoang–Matsuoka 4.7](trace-index/) | [Canonical powers one step below the extremal trace index](trace-index/trace-index.pdf) | [174 certificates](trace-index/census-certificates.json) · [Python 3.9+ checker](trace-index/verify_certificates.py) |

The conjecture links open the project folders. The titles open the PDFs. Run the commands below from the repository root. [SHA256SUMS](SHA256SUMS) lists checksums for both manuscripts and their verification files.

## Embedding dimension and type of Frobenius generalized numerical semigroups

**Project** [`type-bound/`](type-bound/) · [Bhardwaj and Cisto, Conjecture 3.5](https://arxiv.org/pdf/2505.11091#page=11)

Let $S\subseteq\mathbb N^d$ be an almost symmetric generalized numerical semigroup with $2d+2$ minimal generators. How large can its type be?

The sharp upper bounds are **3, 2 and 1** in dimensions 1, 2 and 3, respectively. No such semigroup exists for $d\ge 4$. The one-dimensional bound is due to [Moscariello](https://arxiv.org/abs/1507.05949). In higher dimensions a stronger result classifies the possible pairs of embedding dimension and type up to $3d$ for all generalized numerical semigroups with a unique coordinatewise maximal gap.

Corollary 1.2 settles the conjecture. Compare it with [the formal statement](type-bound/TypeBound.lean#L2523-L2526) and [the sharpness witnesses](type-bound/TypeBound.lean#L3586-L3591). Run with Lean 4.19.0 and its standard library.

~~~sh
lean -t0 -j1 -DwarningAsError=true type-bound/TypeBound.lean
~~~

## Canonical powers one step below the extremal trace index

**Project** [`trace-index/`](trace-index/) · [Hoang and Matsuoka, Conjecture 4.7](https://arxiv.org/html/2610.05150v1#S4)

Let $R=k[[H]]$ be a numerical semigroup ring over any field, with embedding dimension $v$, maximal ideal $\mathfrak m$ and canonical fractional ideal $K$. How long does the trace of $K^j$ contain $\mathfrak m$? Write $\sigma(R)$ for the supremum of the nonnegative integers $j$ with this property.

When $v\ge 4$ and $\sigma(R)=v-2$, the manuscript classifies the semigroups into **four families**. The type is two or three. It is three exactly when $K^{v-2}\cong_R\mathfrak m$. In this case $\mathfrak m=t^eK^{v-2}$ for the normalized monomial canonical ideal $K$ of Section 1 and multiplicity $e$.

Theorem 1.1 states the result. Sections 2–4 give the general proof. The Python check below covers 174 individual examples from the census through genus 40. A successful run ends with `Verified 174 records.` This check does not establish exhaustiveness or prove the general statement.

~~~sh
python3 -B trace-index/verify_certificates.py trace-index/census-certificates.json
~~~

## Review status

OpenAI Codex assisted with the manuscripts, software and formalization. Separate Codex instances reviewed the arguments internally. The Lean verification covers the specified results in the first manuscript. Neither manuscript has undergone external peer review. No claim of priority is made.

## Version history

- [14 December 2026 · Revised PDFs](https://github.com/HenryWu0728/math/commit/c184f550eaade28f3006e3bd83c6f231d178ce8f) identify the project initiator and describe AI use in both projects. The mathematical content is unchanged.
- [14 December 2026 · First public version](https://github.com/HenryWu0728/math/tree/c109c786f7ecffc4635a600c9f325753950165cb) includes both manuscripts, the Lean proof, the census certificates and the checker.
