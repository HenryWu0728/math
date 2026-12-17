# Regular sequences of three power sums

[![CKW Lean](https://github.com/HenryWu0728/math/actions/workflows/ckw-lean.yml/badge.svg?branch=main)](https://github.com/HenryWu0728/math/actions/workflows/ckw-lean.yml)

Working paper · 17 December 2026 · Research project initiated by Zhuoheng Wu

[Paper (PDF)](three-power-sums.pdf) · [LaTeX source](three-power-sums.tex) · [Lean proof](lean/CKW.lean) · [Verification record](lean/VERIFICATION.md) · [Exact checks](computations/README.md) · [All manuscripts](../README.md#manuscript-directory)

## Main result

For $0<a<b<c$ with $\gcd(a,b,c)=1$, put $p_n=X^n+Y^n+Z^n$. Theorem 1.1 proves [Conca, Krattenthaler and Watanabe, Conjecture 2.10](https://arxiv.org/pdf/0801.2662#page=6).

$$
p_a,p_b,p_c\text{ form a regular sequence in }\mathbb C[X,Y,Z]\quad\Longleftrightarrow\quad 6\mid abc.
$$

The key observation is local. If $x,y$ are units in $\overline{\mathbb Q}_3$ and three distinct positive integers $n$ satisfy $1+x^n+y^n=0$, then all three integers have the same $3$-adic valuation. In the presence of an even degree, a common projective zero can be normalized to give such units. The gcd condition and divisibility by three then give a contradiction.

## Lean formalization

[Theorem 1.1 in Lean](lean/CKW.lean) covers all positive degrees satisfying the hypotheses above. The proof uses finite polynomial expansions for the local argument.

| Declaration | Statement |
| --- | --- |
| [`CKW.ckw`](lean/CKW.lean#L17-L21) | The equivalence above, using mathlib’s `RingTheory.Sequence.IsRegular` |
| [`CKW.ckw_zeros`](lean/CKW.lean#L24-L32) | The origin is the only common complex zero if and only if $6\mid abc$ |

[Check.lean](lean/Check.lean) expands the power sums and checks the exact axiom dependencies of both theorems. They use only `propext`, `Classical.choice` and `Quot.sound`. The independent Nanoda checker verified all 61,238 declarations in the exported dependency graph. The quantitative estimate and sharpness examples in Theorem 6.1 remain outside the formalization.

[GitHub Actions](https://github.com/HenryWu0728/math/actions/workflows/ckw-lean.yml) runs the full verification on pushes and pull requests that change the Lean project or its workflow. You can also start a run manually. To reproduce it with Lean 4.37.0, run these commands from the repository root.

```sh
cd ckw-power-sums/lean
lake exe cache get CKW
sh verify.sh --external
```

For the Lean-only checks, use `sh verify.sh`. See the [proof map and external checker instructions](lean/README.md) and the [verification log](lean/verification.log).

## Reading the proof

| Pages | Argument |
| --- | --- |
| 1–2 | Theorems 1.1 and 1.2 and the reduction to units at 3 |
| 3–4 | A multiple of 3 determines both the valuation of a local parameter and coefficients in a truncated polynomial ring |
| 5–6 | A binomial expansion restricts when two degrees prime to 3 can give simultaneous zeros |
| 6–8 | Sections 4 and 5 exclude both divisibility patterns. Remark 5.1 shows why the quadratic term in (5.3) matters |
| 9–10 | Theorem 6.1 gives a sharp bound for approximate zeros and examples attaining it |

The paper addresses regularity. The more general description of all common projective zeros when $6\nmid abc$ in [Melánová, Sturmfels and Winter, Conjecture 12](https://arxiv.org/pdf/2106.13981#page=6) is outside its scope.

## Verification

OpenAI Codex contributed substantially to the mathematical arguments, writing, software and formalization. A separate Codex session reviewed the written proof internally. The manuscript has not undergone external peer review. No priority claim is made.

The proof is independent of computation. The [optional checks](computations/README.md) test the local expansions and sharpness examples, and separately exclude common zeros by modular elimination for all 80,954 eligible triples with $c\le100$. See the [build instructions](../README.md#rebuild-a-manuscript) to compile the standalone TeX file.
