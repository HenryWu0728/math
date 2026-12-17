# Exact checks, 2026-12-17

**Computational evidence.** None of these finite tests is an input to the general proof. The two JSON reports contain the versions, architecture and outputs. The runs used CPython 3.13.18 on arm64 macOS 27.3, python-flint 0.9.0 and FLINT 3.6.0. There is no random sampling or floating-point inference.

Run from the project directory with a local Python environment.

```sh
uv venv --cache-dir .cache/uv --python 3.13 .venv
uv pip install --cache-dir .cache/uv --python .venv/bin/python python-flint==0.9.0
.venv/bin/python computations/check_local.py
.venv/bin/python computations/check_examples.py
.venv/bin/python computations/check_triples.py 100
```

The development environment also contained SymPy 1.14.0, mpmath 1.3.0 and NumPy 2.5.5. These scripts do not import them. Keep Python assertions enabled. On 2026-12-17 a second run of each command reproduced the corresponding JSON report byte for byte.

## Local calculations

[Source](check_local.py) · [Output](local.json)

* The three coefficients in the comparison for Q = 3 are polynomials over the field of three elements in the variable A after substituting B = −1 − A. The gcd of the constant and linear coefficients still has two cubic factors after removing A and A+1. Including the quadratic coefficient gives the monic gcd A³(A+1)³. The displayed cubic in the paper leaves a nonzero quadratic-coefficient remainder 2A+2. For (2,84,119), set U=x² and V=−1−U. The univariate resultant of 1+U⁴²+V⁴² and (1−U¹¹⁹−V¹¹⁹)²−4(UV)¹¹⁹ has 3-adic valuation 76. Squaring x¹¹⁹+y¹¹⁹=−1 gives 1−x²³⁸−y²³⁸=2(xy)¹¹⁹. Squaring again yields the second polynomial. It is used only as a necessary condition.
* The rational binomial identities and group bounds were tested on 64,692 coefficients. The code specifies the numerator and denominator lists, the six valuations of r−1 and the index range, including negative r−1 with positive r.
* Independent arithmetic for the first sharpness example uses the ring modulo 27 obtained by adjoining i²=−1 and T³=3(i−T). The first polynomial is irreducible modulo 3 and the second is Eisenstein over that unramified ring. Since T has valuation 1/3, cubing a principal unit of depth at least 1/3 three times gives 1 modulo 27. Thus 8 can be inverted modulo 27 in the exponent. The power 81 lifts elements of the residue field with nine elements to their Teichmüller representatives modulo 27. The values for degrees 3, 8 and 33 are 5/3, at least 3, and 5/3. A JSON null means zero to working precision.
* For s = 1 through 30, the exact quotient of precision 33 uses a root T of (1+(1+T)⁶+(2+T)⁶)/2. The leading coefficient is normalized by the modular inverse of 2. The defining polynomial is Eisenstein at 3. Setting x=1+T, y=−2−T, the third sum has valuation s+1 in every case. In either quotient the valuations of different nonzero terms of degree below the ramification degree have distinct fractional parts. This justifies reading valuations below the working precision from the power basis.

## Direct checks of Sections 6 and 7

[Source](check_examples.py) · CPython 3.13.18, python-flint 0.9.0, same environment as above. Run with assertions enabled.

The script evaluates the sums directly modulo 9 in two separate rings over the unramified quadratic extension with $i^2=-1$. Each defining polynomial is Eisenstein, so in degree $h$ the order of 9 in the parameter $T$ is $2h$. These calculations use the power basis and the ring helper from the local checks.

- For $T^3=3(i-T)$, the script lifts the two eighth roots one digit at a time, starting at $1+i$ and $1-i$. It finds $S_8=0$, $S_3=3T^2$ and $S_{33}=-3T^2$ modulo 9. Thus the two nonzero sums both have valuation $5/3$.
- For $T^9=3i$, take $x=[1+i]+T$ and $y=-1-x$. The ninth power of $1+i$ gives its Teichmüller representative modulo 9. The script checks $S_1=0$, $v(S_{72})=4/3$ and $v(S_{75})=10/9$. This tests the first example of Theorem 7.1.

## Independent elimination test

[Source](check_triples.py) · [Output](triples.json)

The script enumerates all three-element subsets of {1,...,100} with gcd 1 and product divisible by 6. If a projective zero existed, its ratios would be algebraic by pairwise elimination. At a prime p one can normalize by a coordinate of minimum valuation, permute it to the last position, and reduce. The first remaining coordinate must annihilate all three pair polynomials

\[
 R_{i,j}(X)=(1+X^i)^j-(-1)^{i+j}(1+X^j)^i.
\]

A gcd equal to 1 in the polynomial ring over the field of p elements excludes the zero. This implication needs no converse and covers identically zero pair polynomials. A prime where the test is inconclusive is followed by the next prime. The primes 5, 7, 11, 13, 17 and 19 together excluded all 80,954 eligible triples. The run gives a check by a method independent of the local proof at 3. It does not improve the overall search range in the stronger computational result of [Melánová, Sturmfels and Winter, Theorem 13](https://arxiv.org/pdf/2106.13981).

## Development corrections

An exploratory elimination with the wrong sign in the squared factor for (2,84,119) was discarded when it contradicted the explicit residue example. The retained calculation uses the minus signs derived above. An initial attempt to divide the Eisenstein polynomial's coefficients by 2 in the integers failed its assertion. The current implementation divides in the local coefficient ring, where 2 is invertible.
