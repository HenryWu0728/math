# Canonical powers one step below the extremal trace index

Lean 4 proofs for [Zhuoheng Wu’s paper](https://github.com/HenryWu0728/math/blob/main/trace-index/trace-index.pdf), manuscript dated 12 December 2026.

[中文导读](GUIDE-ZH.md) · [Verification and scope](VERIFICATION.md) · [Theorem index](DECLARATIONS.md) · [Full audit log](audit-4.13.0-rc3.txt)

[Manuscript.lean](Manuscript.lean) imports the whole development. The numerical part proves the classification using semigroup arithmetic. The algebra part works in Mathlib power series over an arbitrary field and relates linear maps, module generators and products to those computations.

| Result | Where to start |
|---|---|
| Type, isomorphism and generator counts | [Theorem 1.1](Rank.lean) |
| Four families in both directions | [Theorem 1.2](RingClassification.lean) |
| Trace filtration, dimensions and saturation | [TraceLaw](TraceLaw.lean), [Manuscript](Manuscript.lean) |
| Minimal exponents and stabilization of every power | [Theorem 5.1](PowerLaw.lean), [Consequences](Consequences.lean) |
| Fiber cone presentation, regularity and socle | [FiberRing](FiberRing.lean), [ConeCriteria](ConeCriteria.lean) |
| Multiplicity bounds and sharpness | [StrictBound](StrictBound.lean), [Sharp](Sharp.lean) |
| Arithmetic progression criterion | [Theorem 8.1](EquationEight.lean) |

## Reproduce the checks on macOS

From the extracted project directory, with Git, elan and Python 3.9 or later installed, run

```sh
shasum -a 256 -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.13.0-rc3
lake exe cache get
python3 -B verify.py --single
lake build Manuscript
python3 -B checks/compare.py
```

The verifier rebuilds in a fresh directory and checks the axiom dependencies of all 659 named theorems. Lake builds the individual modules for editor use. The last command imports the compiled project and compares each axiom set with the full audit log. A separate [standard-library check](audit-4.19.0.txt) covers 491 of the same theorems under Lean 4.19.0. The included logs were produced on Windows. Platform-specific build products are excluded.

## Scope

The proofs start with the normalized monomial canonical module specified in §1. The fiber cone results include the one-dimensional tests by regularity of X and the socle modulo X. General dualizing theory and the deductions from those tests to the homological definitions of Cohen–Macaulay and Gorenstein rings are outside the development. [Certificates.lean](Certificates.lean) verifies arithmetic bounds and residue tests from the appendix. The full census was not replayed in Lean.
