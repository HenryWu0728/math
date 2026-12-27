# Three power sums in Lean

This project formalizes [Conca, Krattenthaler and Watanabe, Conjecture 2.10](https://arxiv.org/abs/0801.2662). For positive integers $a<b<c$ with $\gcd(a,b,c)=1$, write $p_n=X_0^n+X_1^n+X_2^n$.

* [`CKW.ckw`](CKW.lean) proves that $[p_a,p_b,p_c]$ is a regular sequence in $\mathbb C[X_0,X_1,X_2]$ if and only if $6\mid abc$. The statement uses mathlib's `RingTheory.Sequence.IsRegular` on the polynomial ring as a module over itself.
* [`CKW.ckw_zeros`](CKW.lean) proves the same equivalence with the condition that every common complex zero equals the origin.

## Theorem 1.2 on its own

For units $x,y$ in $\overline{\mathbb Q}_3$ and three distinct positive integers $a,b,c$, suppose $1+x^n+y^n=0$ at all three indices. Then $v_3(a)=v_3(b)=v_3(c)$. There is no ordering, gcd or parity hypothesis.

* [`CKW.theorem_1_2`](CKW/Theorem12.lean#L76) uses the same normalized additive valuation for coordinates and indices. [`CKW.equal_unit_indices`](CKW/Theorem12.lean#L52) takes norm-one coordinates and concludes equality of the multiplicities of three. The lemmas `v3_zero_iff` and `v3_natCast` relate the two statements.
* [LocalIndices](CKW/LocalIndices.lean) cubes both coordinates whenever all three indices are divisible by three. Once a degree is prime to three, [`Base.close`](CKW/Local.lean#L162) rules out a multiple of three among the other degrees. [Theorem12](CKW/Theorem12.lean) applies this argument in a finite extension containing the two units. It uses the field construction in [ProfileBridge](CKW/ProfileBridge.lean). The argument does not invoke the bounds for approximate zeros or the MSW classification.

To check only Theorem 1.2, run the following from this directory. The [standalone test](CheckLocal.lean) imports only `CKW.Theorem12` and expands both statements.

```sh
lake exe cache get CKW.Theorem12
lake build CKW.Theorem12
lake env lean -DwarningAsError=true CheckLocal.lean
```

To replay only these two declarations and their dependencies from an empty environment, continue with

```sh
lake env leanexport CKW.Theorem12 -- CKW.theorem_1_2 CKW.equal_unit_indices > .lake/local12.ndjson
lake env leanchecker-paranoid --from-export .lake/local12.ndjson
: > .lake/local12.types
lake env nanoda_bin nanoda-local.json
```

## The sharp bound for approximate zeros

[`CKW.theorem_6_1`](CKW.lean#L36-L48) proves Theorem 6.1, including equality for every spacing. Write $S_n=1+x^n+y^n$ for units $x,y$ in $\overline{\mathbb Q}_3$. The valuation in [Bound](CKW/Bound.lean) satisfies $v(3)=1$ and $v(0)=+\infty$. On nonzero elements it is the quotient of the logarithms of the norms of the element and of $3$.

For $I=\{a,b,c\}$ with $0<a<b<c$, write $n=3^{r_n}d_n$ with $3\nmid d_n$. [Indices](CKW/Indices.lean) defines `Mixed` to mean that the three $r_n$ are not all equal. The spacing $s(I)$ is the maximum of $0$ and the values $v_3(d_j-d_i)$ over $i<j$ in $I$ with $r_i=r_j$. Under `Mixed`, [`CKW.bound`](CKW/Bound.lean#L129) proves

$$
\min_{n\in I}v(S_n)\leq\max\{5/3,1+s(I)\}.
$$

This bound needs no gcd or parity hypothesis. [`CKW.sharpness`](CKW/Sharpness.lean#L81) realizes equality for each $s\ge 0$ with $s(I)=s$, $\gcd(I)=1$ and $6\mid abc$. The two declarations below also specify which sums vanish exactly.

| Declaration | Indices | Exact zeros | Minimum valuation |
| --- | --- | --- | --- |
| [`CKW.Sharp.at_zero`](CKW/Sharpness.lean#L34) | $3,8,33$ | $S_8=0$ | $5/3$ |
| [`CKW.Sharp.at_positive`](CKW/Sharpness.lean#L51) | $1,6,3(2+3^s)$ for $s\ge 1$ | $S_1=S_6=0$ | $1+s$ |

## Exact optimum for distinct degree valuations

[`CKW.theorem_7_1`](CKW.lean#L52) takes the normalized degrees $m, d3^k, e3^{k+r}$ with $3\nmid mde$ and $k,r>0$, in order of valuation. Write $B$ for the supremum of the minimum of the three valuations of the sums over all unit pairs. Lean proves

$
 B=\max\left(\{1\}\cup\left\{1+\frac{1}{3h(d)}:(\xi,\eta)\in\mathcal P\right\}\right)
 \le 1+\frac{1}{3\cdot 3^r}.
$

* [Profile](CKW/Profile.lean) defines the orders, leading coefficients and constants from Sections 2 and 7. `Entry` is the retention criterion for $\mathcal P$ with $l=k-1$. [ProfileEntry](CKW/ProfileEntry.lean) proves that only the digits $1,2$ need to be tested for each prime-to-three part. [ProfileFinite](CKW/ProfileFinite.lean) proves finiteness of the residue pairs by elimination. This is a proof of the finite criterion. The file does not implement an enumerator.
* [ProfileD](CKW/ProfileD.lean) proves both local inequalities using integer depths. [ProfileBridge](CKW/ProfileBridge.lean) compares these depths with the logarithmic valuation. [ProfileUpper](CKW/ProfileUpper.lean) assigns a candidate upper bound to every pair of units. [ProfileLift](CKW/ProfileLift.lean) and [ProfileRealize](CKW/ProfileRealize.lean) construct units meeting each candidate lower bound.
* [ProfileMax](CKW/ProfileMax.lean) proves that $B$ is a greatest element of **both** the attainable values and the finite candidate set. The case $\mathcal P=\varnothing$ has optimum $1$. [ProfileFamily](CKW/ProfileFamily.lean) and [`CKW.profile_sharpness`](CKW/ProfileMax.lean#L93) give equality for every $k,r$ with $m=1$, $e=3^{r+1}-1$, $d=1+3^r e$. The formal statement checks the gaps, gcd and divisibility by six.

## Projective zeros in Section 8

[SectionEight](SectionEight.lean) imports the CKW library and the subsequent MSW classification. This is a separate final module so the dependency order is CKW, MSW, then SectionEight. The regular-sequence theorem and Sections 6–7 are independent of MSW.

* [`CKW.theorem_8_1`](SectionEight.lean#L38) proves the necessary valuation pattern and the description of the three boundary classes if the pattern fails. [`CKW.odd_classification`](SectionEight.lean#L24) proves that the boundary classes exhaust the zeros even if the pattern holds. Thus the full-support hypothesis in the first implication is impossible.
* [`CKW.proposition_8_3`](SectionEight.lean#L131) includes all three possible residue coincidences. [`CKW.units_cyclotomic`](SectionEight.lean#L98) proves the stronger statement for nonzero coordinates in any field of characteristic zero. The proof transfers two polynomial identities from the complex classification by the Nullstellensatz over the rationals. It needs neither the residue coincidence nor the condition on divisibility by three.

The Section 8 proofs use these later results in place of the manuscript's local arguments. [Check.lean](Check.lean) expands the valuations and power sums, checks both equality families in Section 6, verifies the example $B(\{1,72,75\})=10/9$ and checks the Section 8 conclusions against their original hypotheses. Together with [CheckLocal.lean](CheckLocal.lean), nineteen guards check the exact outputs of `#print axioms`.

## Reproduce the checks

Use Lean 4.37.0 with the toolchain and Lake manifest in this directory. The mathlib revision is `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Keep both proof projects in the repository. From `ckw-power-sums/lean` with the pinned tools available, run

```sh
(cd ../../msw-power-sums/lean && lake exe cache get CKW MSW)
sh verify.sh
```

The cache command is only for a first setup. The MSW Lake workspace builds both libraries against the same revision of mathlib. To build only the original conjecture and Sections 6–7, run `lake build CKW` here. The script builds the proof, checks the expanded specifications and replays the project's declarations with `leanchecker`. For an additional check of the complete proof dependency graph, use

```sh
sh verify.sh --external
```

This mode requires `leanexport`, `leanchecker-paranoid` and `nanoda_bin`. It exports the 19 declarations and their dependencies to `.lake/ckw.ndjson`, checks that file from an empty kernel environment and runs the external Nanoda checker with [nanoda.json](nanoda.json). The configuration rejects any axiom outside the three listed below. Nanoda writes the theorem types to `.lake/ckw.types`. Allow about 540 MiB for the export in addition to the Lean toolchain, dependencies and build products.

The [verification record](VERIFICATION.md) identifies the tested versions, the scope of each check and the archived output.

## Proof map

1. [Depth](CKW/Depth.lean), [Residue](CKW/Residue.lean) and [DVR](CKW/DVR.lean) use a uniformizer and integer depths. The depth of 3 is the ramification index. The residue field has a multiplicative section whose reduction modulo 3 is additive. The actual section comes from mathlib's Teichmüller lift.
2. [Cube](CKW/Cube.lean) relates sums at indices differing by a power of 3. [Approx](CKW/Approx.lean), [Blocks](CKW/Blocks.lean), [Cells](CKW/Cells.lean) and [Chart](CKW/Chart.lean) replace the local exponent by a positive integer to the required accuracy and telescope a finite polynomial expansion. [Base](CKW/Base.lean) chooses enough precision for division by 3 even at the first index.
3. [MainTerm](CKW/MainTerm.lean), [Order](CKW/Order.lean) and [Tie](CKW/Tie.lean) compute the depths of the summands and prove that cancellation of a minimum forces equality for two adjacent summands. [Taylor](CKW/Taylor.lean), [Lead](CKW/Lead.lean) and [Multiple](CKW/Multiple.lean) determine the possible orders and leading coefficients at an index divisible by 3.
4. [Distinct](CKW/Distinct.lean) excludes unequal positive powers of 3 in two indices. [Pair](CKW/Pair.lean), [Quadratic](CKW/Quadratic.lean) and [One](CKW/One.lean) handle just one multiple of 3, retaining the quadratic term for the power 3. [Half](CKW/Half.lean), [Large](CKW/Large.lean), [Constants](CKW/Constants.lean) and [Lift](CKW/Lift.lean) handle the endpoint orders after powering the coordinates. [Local](CKW/Local.lean) concludes the mixed-index case for exact zeros.
5. [Units](CKW/Units.lean) excludes zero residues by the gcd and parity conditions. [Field](CKW/Field.lean) passes to the finite extension of the 3-adics generated by the coordinates. [Zeros](CKW/Zeros.lean) applies the Nullstellensatz to the ideal over the rationals using the algebraic closure of the 3-adics. It transfers the resulting variable powers in the ideal to the complex numbers.
6. [Coprime](CKW/Coprime.lean) eliminates each variable in turn to prove relative primality of the first two forms. [Socle](CKW/Socle.lean) and [Sufficient](CKW/Sufficient.lean) prove injectivity of multiplication by the third form modulo the first two. For the converse, [Regular](CKW/Regular.lean) uses a determinant identity to rule out regular triples in proper two-generated ideals. [Necessary](CKW/Necessary.lean) applies it to the lines through the explicit common zeros when divisibility fails.

## From exact zeros to Theorem 6.1

* [Precision](CKW/Precision.lean) turns a strict inequality above the bound into an integer depth. For ramification index $e$ this depth is $\max\{e+\lfloor 2e/3\rfloor+1,e(s+1)+1\}$. After division by $3$, the strict margin retains the coefficient of valuation $2/3$.
* [Adjustment](CKW/Adjustment.lean) uses Hensel's lemma to impose a zero at a degree prime to three. A geometric sum shows that the correction preserves the full required precision. [Indices](CKW/Indices.lean) removes common powers of three from the indices by powering both units. [Bound](CKW/Bound.lean) works in the finite extension generated by those units and converts the depth calculation back to the normalized valuation.
* For positive spacing, [Roots](CKW/Roots.lean) takes $2u^3=3(1+u)^2$ and constructs $x+y=-1$, $xy=1+u$. These identities give the two exact zeros. [Positive](CKW/Positive.lean) uses repeated cubing to show $3^{s+1}\mid S_{3(2+3^s)}$ in the valuation ring.
* At spacing zero, [Endpoint](CKW/Endpoint.lean) chooses $i^2=-1$ and $t^3=3(i-t)$. The finite representatives $(1+i)(1+t)^8$ and $(1-i)(4-t)^8$ give the required congruences modulo $(9,3t^2)$. [Eighth](CKW/Eighth.lean) selects square roots three times to obtain $x^8=1+t$ and $y^8=1-3-t$ in the prescribed classes modulo $3$. The cubes are unchanged modulo $9$, so $S_3$ and $S_{33}$ still have valuation at least $5/3$, while $S_8=0$.
* [Sharpness](CKW/Sharpness.lean) checks the indices and uses the upper bound to turn the lower estimates into equality. The upper bound is proved before either construction.

All 19 exported declarations depend exactly on `propext`, `Classical.choice` and `Quot.sound`.
