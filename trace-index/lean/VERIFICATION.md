# Canonical powers one step below the extremal trace index

Lean 4 supplement to [Zhuoheng Wu’s manuscript](https://github.com/HenryWu0728/math/blob/main/trace-index/trace-index.pdf), 12 December 2026. The source PDF has Git blob ID `484d8189660a1d29c32a23656ed0e5912d06ec68`. Developed with OpenAI Codex. [中文导读](GUIDE-ZH.md) · [Declaration index](DECLARATIONS.md)

## Main results

* [Theorem 1.1](Rank.lean) is `TraceIndex.Series.theorem_1_1`. The input is a cofinite additive submonoid with a Frobenius gap, a coefficient field, q ≥ 2, trace index q, embedding dimension q+2, and its least positive exponent e. The theorem gives r = 2 or 3, the equivalences between r = 3, a linear equivalence of the q-th power with the maximal ideal, and equality after multiplication by the monomial of degree e. It gives the minimal generator number j+r−1 for every 1 ≤ j ≤ q.
* [Theorem 1.2](RingClassification.lean) is `TraceIndex.Series.theorem_1_2`. It gives the two directions of the classification for a given numerical semigroup. The right side uses only [the arithmetic parameters](Families.lean), coprimality, positive step and generation. Minimality and the offsets are proved in `sufficiency`. [Parameters](Unique.lean) proves uniqueness of the progression and the remaining atom. The classification proof uses no census or example list.
* [Theorem 5.1](PowerLaw.lean) is `TraceIndex.theorem_5_1`. It determines all minimal exponents and the first stable power, including both thresholds in row B. The generator lists are equalities of predicates, so duplicate monomials at the tie are counted only once.

## What is modeled

[Series.lean](Series.lean) uses Mathlib's `PowerSeries K` for a field K. The ring `ringOf S K` is the subring supported on H. The module `maximal S K` consists of the supported series with zero constant term. The starting canonical module is the **normalized monomial choice in §1**. Its offsets are F−f for pseudo-Frobenius gaps f. The type is counted by these offsets and is also the minimal number of generators of this module. The usual identification with an abstract dualizing module is an input convention from the manuscript. No theorem here constructs dualizing modules in general.

* `Power S j` means jB+H. `pow_product` proves the support equality for finite sums of products in arbitrary degrees, including the converse by decomposition of each series. `actual_iff` identifies iterated multiplication from degree one.
* [Maps.lean](Maps.lean) defines trace by finite sums of images under all R-linear maps into the copy of R in the ambient series ring. Multiplication by the conductor monomial proves that every map is multiplication by its value on 1. `trace_iff` identifies the entire support predicate, and `index_bridge` identifies the index defined by containment for every j.
* [Iso.lean](Iso.lean) uses genuine R-linear equivalences. The forward implication uses orders of nonzero power series. The reverse implication constructs multiplication by a monomial. [Rank.lean](Rank.lean) allows arbitrary series as generators, and proves a lower bound by a linear injection over the coefficient field at the minimal exponents. Only the upper bound chooses monomials.

## Verification

Python 3.9+, Git and elan are used by the verifier. Run from this directory. Both builds use a fresh temporary directory and ignore existing project object files.

### Standard library

```sh
elan toolchain install leanprover/lean4:v4.19.0
python3 -B verify.py --core
```

This mode checks the numerical semigroup arguments, including `numerical_main` and `four_families`. The power-series modules require the next build.

### Power series and numerical results together

```sh
elan toolchain install leanprover/lean4:v4.13.0-rc3
lake exe cache get
python3 -B verify.py
```

The Mathlib revision and transitive revisions are pinned in [lake-manifest.json](lake-manifest.json). Keep the default `.lake/packages` layout for a native Lake build. A matching existing Lake package cache can be supplied as `--packages /path/to/.lake/packages`. The Windows checks used this option. The verifier checks Git HEAD for each dependency. It trusts the installed Lean distribution, the selected dependencies and their compiled artifacts. If the historical cache is unavailable for your platform, build the required Mathlib modules from source at the project root. The package contains no platform-specific binaries.

The optional `--single` flag joins the standard-library sources in dependency order as one module, leaving the algebra modules separate. It reduces compiler startup costs. The verifier appends a `#print axioms` command for every theorem, including private helpers, and checks the returned names and the dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Warnings are errors. The older compiler's unused-variable linter is disabled for the numerical sources because it handles uses in arithmetic tactics differently. The Python checks complement kernel checking and do not establish fidelity to the manuscript on their own.

## Native Lake project

The default library target is `Manuscript`. Run `lake build Manuscript` from the package root for interactive work. Its module imports reach every proof file. The project's [manifest](lake-manifest.json) and [Lake configuration](lakefile.toml) point to the same dependency directory as the verifier. The Lake build and the independent axiom audit serve different purposes. Lake may display linter messages from cached dependencies or from the old numerical linter. The reproducible audit uses the exact options above.

After `lake build Manuscript`, run `python3 -B checks/compare.py`. The [import test](checks/NativeAudit.lean) checks 655 public theorems and four private helpers. The [comparison script](checks/compare.py) normalizes private module names and compares dependency sets with the full audit log. The [native output](checks/native-output.txt) is from the Windows build using `lake --old --no-cache build Manuscript` with pinned dependencies available locally. The test harness pointed Lake to local paths for the cached packages other than ProofWidgets. The distributed manifest uses Git revisions for portability.

## Scope beyond the main theorems

The [section-by-section account](GUIDE-ZH.md) gives the exact scope of the formalized statements. The computations in the appendix are independent of these proofs. The displayed theorems are for the specified normalization. [Theorem 8.1](EquationEight.lean) proves the two ring conditions for any power-series rescaling containing 1. [Normalization](Normalization.lean) identifies the adjoined ring, [Intermediate](Intermediate.lean) computes its Jacobson radical, and [Support](Support.lean) handles arbitrary principal generators. [Corollary 4.3](Pairs.lean) proves the bijection in both directions. [Corollary 4.4](TraceLaw.lean) and [the boundary count](Counting.lean) describe the surviving exponents and their counts. [Coordinates](Coordinates.lean) supplies surjective coefficient projections with the stated kernels. [Kernels](Kernels.lean) identifies the torsion and [ExactSequence](ExactSequence.lean) proves exactness for positive degrees. [Cokernel](Cokernel.lean) gives the cokernel dimension in degree zero. [Rees](Rees.lean) constructs the actual fiber cone using finite outer support. [Presentation](Presentation.lean) proves the defining relations by coefficient reduction. [FiberRing](FiberRing.lean) proves that substitution is surjective, identifies its kernel, and obtains a ring isomorphism. For the binary rows an auxiliary third variable is set to zero. [Regularity](RegularX.lean) proves injectivity of multiplication by X precisely in the absence of torsion. [Socle](Socle.lean) computes the socle after reduction by X when X is regular. [ConeCriteria](ConeCriteria.lean) identifies the one-generator socle criterion with type two. [Manuscript](Manuscript.lean) includes the intersection and saturation results for series. The equivalence with the general definitions of Cohen–Macaulay and Gorenstein rings via depth, dimension or injective dimension is outside this formalization.

[Sharp](Sharp.lean), [Examples](Examples.lean), [Figure](Figure.lean) and [Rescaled](Rescaled.lean) contain the illustrative semigroups, the sharpness families and the normalization example. [Removing](Removing.lean) proves all four identities in Lemma 4.1. [Certificates](Certificates.lean) proves the bounds and residue tests used by the computational appendix. Its numerical census has not been rerun in Lean.
