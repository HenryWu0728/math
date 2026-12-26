module

public import CKW.Field
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace MSW
open CKW

/-- Four symmetric rational functions, evaluated on the chart [x:y:1]. -/
structure Invariants {F : Type*} [Field F] [CharZero F]
    (d : ℕ) (I J K D : ℚ) (x y : F) : Prop where
  first : (I : F) = (x + y + 1)^3 / (x*y)
  joint : (J : F) = (x + y + 1) * (x*y + x + y) / (x*y)
  second : (K : F) = (x*y + x + y)^3 / (x*y)^2
  diff : (D : F) = ((y^d - 1) * (1 - x^d) * (x^d - y^d))^2 / (x*y)^(2*d)

/-- Normalized solutions realizing the same four rational invariants at all places. -/
structure Realizations (a b c : ℕ) (I J K D : ℚ) : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], ∃ x y : PadicAlgCl p,
    x ≠ 0 ∧ y ≠ 0 ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
    S x y a = 0 ∧ S x y b = 0 ∧ S x y c = 0 ∧ Invariants (b-a) I J K D x y
  arch : ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
    S x y a = 0 ∧ S x y b = 0 ∧ Invariants (b-a) I J K D x y

/-- Restrictions on the first three rational invariants from the finite places. -/
structure IntegralInvariants (a b c : ℕ) (I J K : ℚ) : Prop where
  first : ∃ i : ℤ, I = i
  joint : J = 0 ∨ J = 2
  second : ∃ k : ℤ, 3 * K = k
  exception : (∃ k : ℤ, K = k) ∨ (a = 1 ∧ 3 ∣ b ∧ 3 ∣ c)

end MSW
