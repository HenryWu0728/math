# What an infinite family would have to satisfy

[Documents and verification](README.md) · [Finiteness theorems](#finiteness-theorems) · [Explicit local restrictions](#explicit-local-restrictions) · [Other results](#other-results) · [What remains](#what-remains)

The papers address [Question (5) of Daans, Gajović, Man and Yatsyna](https://arxiv.org/pdf/2502.11222#page=9). The conclusions below are claims of working papers with internal AI review. The general question remains unresolved in this collection.

Let $K$ be a finite totally real number field, $n=[K:\mathbb Q]$, and $O=\mathcal O_K$ its full ring of integers. Count fields up to isomorphism. We assume $P(O)\le3$, equivalent here to $P(O)=3$. For the lower bound see [the first paper, §1](integral-pythagoras.tex#L84-L131). All sums below involving dyadic places run over $v\mid2$. Write $e_v$ for the absolute ramification index, $f_v$ for the residue degree, $n_v=e_v f_v$, and $\mathfrak p_v$ for the prime ideal.

$$
\rho=\frac1n\sum_{e_v>1}n_v,\qquad
g=\#\{v\mid2:e_v=1\},\qquad
\tau=\frac1n\sum_{n_v>2}n_v .
$$

Thus $\rho$ and $\tau$ count shares of the total degree. The number $g$ counts places. Put

$$
\mathfrak b=\prod_{v\mid2}\mathfrak p_v^{\lfloor e_v/2\rfloor},\qquad
\nu=\frac{\log N\mathfrak b}{n},\qquad
\mu=\min_{0\ne a\in\mathfrak b}\frac{\log|N_{K/\mathbb Q}(a)|}{n}.
$$

Here $N$ on ideals is the absolute norm and logarithms are natural. At real embeddings use $H(x)=\operatorname{Tr}_{K/\mathbb Q}(x^2)/n$, extended to vectors by their mean square.

## Finiteness theorems

Each row gives a sufficient condition for **only finitely many** such $K$. The positive constants in different rows can differ. They are absolute unless a parameter is specified. No effective list of fields is claimed.

| Sufficient condition | Reference |
| --- | --- |
| Bounded degree, or a fixed upper bound on the least trace of a totally positive element of the codifferent | [Root discriminants, Theorem A and §8](integral-pythagoras.pdf) |
| Some subfield $E$ with both $[K:E]$ and the derived length of its solvable normal closure over $\mathbb Q$ bounded | [Root discriminants, Theorem B](integral-pythagoras.pdf) |
| The prime $2$ is unramified, with arbitrary splitting and no restriction on subfields | [Unramified two, Theorem A](dyadic-finiteness.pdf) |
| $\mu\le\eta_1$ for some absolute threshold $\eta_1>0$ | [Unramified two, Theorem B](dyadic-finiteness.tex#L122-L154) |
| $\tau\le\eta_2$ for some absolute threshold $\eta_2>0$, even if every dyadic place ramifies | [Quadratic completions, Theorem A](quadratic-dyadic.tex#L113-L140) |
| $\rho\le\eta_3$ and either $\sqrt5\notin K$ or $g\le\eta_3 n$ | [Further restrictions, Theorem A](further-restrictions.tex#L101-L142) |

**Why the ideal occurs.** In an equality of sums of integral squares, the square of any signed sum of all roots lies in $2O$. Hence each such sum divided by two lies in $\mathfrak b^{-1}$. When $2$ is unramified these halves are integral. Ramification can destroy integrality even for $K=\mathbb Q(\sqrt2)$ with $P(O)=3$. The equality $(\sqrt2)^2=1^2+1^2$ gives the nonintegral half $(\sqrt2+1+1)/2$. A small $a\in\mathfrak b$ lets the argument work on a succession of principal fractional ideals $a^{-j}O$, where the three-square property transports by scaling.

**Class group interpretation.** In the ordinary ideal class group, put $q=\operatorname{ord}[\mathfrak b]$. Factoring $(a)=\mathfrak b A$ shows that

$$
\mu=\nu+\min_{[A]=[\mathfrak b]^{-1}}\frac{\log N A}{n},\qquad
\frac{\rho\log2}{3}\le\nu\le\frac{\rho\log2}{2},\qquad
\mu\le q\nu .
$$

The minimum is over nonzero integral ideals including $O$. For the last bound take $A=\mathfrak b^{q-1}$. In particular $\rho q\le 2\eta_1/\log2$ suffices. A small value of $\nu$ alone gives no such bound on the least norm in the inverse class by this argument.

**The global bound.** [Theorem A of the first paper](integral-pythagoras.pdf) gives an absolute $D_0$ with $|\operatorname{disc}K|^{1/n}\le D_0$ for every field under consideration. The bound passes to subfields. Hermite–Minkowski then gives bounded-degree finiteness. Every totally positive codifferent element has trace at least $n/D_0$. For each fixed derived length, even the subfields $E$ occurring in row two form a finite set without a bound on $[K:E]$. Bounded root discriminant alone allows infinite totally real towers.

## Explicit local restrictions

These statements are about individual fields. Their numerical thresholds should be distinguished from the existence constants in the finiteness theorems.

- **Parity and the unramified quadratic place.** Every $n_v$ is even, since $7=2^2+1+1+1$ cannot be represented by three squares over an odd-degree extension of $\mathbb Q_2$. There is at most one place of type $(e_v,f_v)=(1,2)$. A place of type $(1,2)$ or $(1,4)$ forces $\sqrt5\in K$. See [Further restrictions, §1](further-restrictions.pdf), [Quadratic completions, Lemma 2.1](quadratic-dyadic.pdf) and [Supplement, Proposition S12.2](integral-pythagoras-supplement.tex#L1742-L1750).
- **The quartic place.** If $\nu\le1019/19904$, no place has type $(1,4)$. This holds in particular for $\rho\le1/7$, or when the kernel of squaring on $O/2O$ has $\mathbb F_2$-dimension at most $n/14$. Under the same bound on $\nu$, if $K$ contains the splitting field of $X^4-X^3-3X^2+X+1$, every $f_v$ is divisible by eight, including at ramified places. See [Further restrictions, Theorem B and §3](further-restrictions.pdf).
- **A ramified quadratic place.** Suppose $K_v=\mathbb Q_2(\sqrt d)$ for $d\in\{2,6,10,14,3,7\}$. Some $x\in O$ congruent to $\sqrt d$ modulo $2O_v$ has $H(x)\le2$ for even $d$, or $H(x)\le3$ for odd $d$. In the even case, at least $n/4$ primes of norm two force $\sqrt2\in K$. See [Quadratic completions, Lemma 2.2](quadratic-dyadic.tex#L241-L285).
- **Concentration on ramified quadratic places.** If the places of type $(2,1)$ contribute at least $49n/50$ to the degree, then $K$ contains exactly one of $\mathbb Q(\sqrt2)$ and $\mathbb Q(\sqrt3)$. Every $e_v$ is even. All dyadic quadratic completions agree with that field locally. [Theorem B](quadratic-dyadic.tex#L142-L169) also lists every $x\in O$ with $H(x)\le3.001$. The 98% condition is for this structural result. The paper gives no numerical value for $\eta_2$.

### Where the quartic and 29 enter

The rational map $f(X)=X-1/X$ organizes the equations $y^2+z^2=u^2+2$. The first inverse images of 1 solve $X^2-X-1=0$. The numerator of $f(f(X))-1$ gives the quartic above. Over the golden quadratic field the two factors are $X^2-hX-1$ and $X^2-uX-1$ for the two golden roots $h,u$. Their discriminants have product 29. Thus the splitting field has degree eight and contains $\sqrt{29}$.

With this splitting field inside $K$ and $\nu\le1019/19904$, choose $v-1/v=h$ and $w-1/w=u$. The test in [§3.3](further-restrictions.pdf) is valid even without assuming $P(O)\le3$. The element $v^2+w^2+2$ is a sum of three integral squares exactly when at least one of

$$
 v^2+4,\quad w^2+4,\quad (v+w)^2+4,\quad (v-w)^2+4
$$

is a square in $K$. The next quadratic equation forces a copy of $\mathbb F_{256}$ in every dyadic residue field. Neither $\sqrt{29}$ nor the quartic is a hypothesis in the finiteness theorem for unramified two.

## Other results

- **Infinite extensions.** For an infinite totally real algebraic extension $L/\mathbb Q$, [Theorem C](integral-pythagoras.pdf) gives $P(\mathcal O_L)=\infty$ if its integers of every bounded absolute logarithmic Weil height form a finite set, or if $[L:L\cap\mathbb Q^{\mathrm{ab}}]<\infty$. The second case answers Question (3) negatively. A proof for infinite extensions alone does not settle Question (5) for unrelated finite fields.
- **Short integers.** The first paper gives a uniform mean-square bound for additive generators. When $2$ is unramified, [Proposition S12.1](integral-pythagoras-supplement.tex#L1685-L1693) gives absolute logarithmic Weil height less than $\log7$, or at most $\log5$ if $\sqrt5$ is absent. Under small $\rho$ and absence of $\sqrt5$, [Theorem D](integral-pythagoras.tex#L841-L864) gives exponential growth below $H=2$ and restrictions at primes up to 401. The finiteness theorem in *Further restrictions* covers these same hypotheses.
- **Arbitrary splitting with small ramification.** [Proposition 5.1](further-restrictions.pdf) gives absolute $\alpha,c,\eta_0>0$ such that if $\rho\le\eta_0$ and $n$ is sufficiently large, some translate in $\mathbb R^n$ of $H\le3-\alpha$ contains at least $\exp(cn)$ algebraic integers. There is no condition on $g$ or the class group. The center need not be integral.
- **Varying curves.** [Proposition 8.1](integral-pythagoras.tex#L865-L881) bounds the exponential growth rate $c$ of points on irreducible curves of bounded total degree over varying fields. For integral first coordinate of $H\le R$, second coordinate of bounded Weil height and fixed projection degree $d$, positive $c$ implies $dc\le\frac12\log R-\frac14$. This controls iteration of degree-two rational maps.
- **Determinant ideals.** For an array with mixed differences in a fractional ideal $J$, the ideals $I_a,I_b$ from a rank-$d$ factorization satisfy $N(I_aI_b J^{-d})\in\mathbb Z_{\ge1}$. [The technical note](determinant-ideals.pdf) uses this integer to bound the mean square after subtracting row and column means. The general estimate permits arbitrary ramification with the norm factor retained. For tables of three-square representations, Theorem B assumes $\nu\le1/100$ and specific rank and position conditions. It forces concentration on proper hypersurfaces on both sides of a signed half-sum of rank at least three. This does not establish finiteness of fields.
- **Conditional spectral consequence.** Assume the external inequalities specified in [Short lists and the different, §1](short-differentials.pdf). For $D(x)=n^{-1}\log N\operatorname{Ann}_O(dx)$ in the module of Kähler differentials, a list distinct modulo $\mathbb Z$ with projected variance at most three and mean $D(x_i-x_j)\le1/80$ over distinct pairs has at most 6100 members. Under the hypotheses of Proposition 5.1 one can select exponentially many integers in the same translated ball with every pair satisfying $D(x_i-x_j)>1/80$. The condition concerns the full different, which may have substantial support away from two.

## What remains

Along **any** infinite sequence of pairwise nonisomorphic examples, $n\to\infty$ while the root discriminants stay bounded. Eventually $\mu>\eta_1$ and $\tau>\eta_2$. In particular the sequence must involve ramification at two and a positive share of the degree in dyadic completions of degree at least four. The following two possibilities remain after passing to subsequences.

1. **$\rho\to0$.** Eventually $\sqrt5\in K$ and there are linearly many unramified places of bounded even residue degree at least six. On a subsequence some one fixed such degree occurs with multiplicity at least a positive multiple of $n$. Every nonzero integral ideal in $[\mathfrak b]^{-1}$ has norm greater than $\exp(\eta_1 n/2)$ eventually, and $\operatorname{ord}[\mathfrak b]\to\infty$. The proof is in [Further restrictions, §1.1](further-restrictions.pdf). Neither existence nor impossibility of these simultaneous conditions is established.
2. **$\rho$ bounded below by a positive constant.** The half-sums can have a nonvanishing normalized denominator cost. A positive share of the degree must also come from completions of degree at least four. These two shares need not come from the same places. The present methods do not rule out this range.

The results give neither an infinite family nor an unconditional finiteness proof covering these two possibilities.
