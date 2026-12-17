module

public import CKW.Necessary
public import CKW.Sharpness
@[expose] public section

/-!
# The Conca–Krattenthaler–Watanabe conjecture for three power sums

The variables of `MvPolynomial (Fin 3) ℂ` are indexed by 0, 1 and 2.
`RingTheory.Sequence.IsRegular` uses the ring as a module over itself.
-/

namespace CKW

/-- Three-variable CKW, with the powers given in their original order. -/
theorem ckw {a b c : ℕ} (ap : 0 < a) (ab : a < b) (bc : b < c)
    (gcd : Nat.gcd (Nat.gcd a b) c = 1) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℂ)
      [powerSum ℂ a, powerSum ℂ b, powerSum ℂ c] ↔ 6 ∣ a * b * c :=
  ⟨necessary ⟨ap, ab, bc, gcd⟩, sufficient ⟨ap, ab, bc, gcd⟩⟩

/-- Equivalent formulation using all affine zeros, including those with a zero coordinate. -/
theorem ckw_zeros {a b c : ℕ} (ap : 0 < a) (ab : a < b) (bc : b < c)
    (gcd : Nat.gcd (Nat.gcd a b) c = 1) :
    (∀ x y z : ℂ, x^a+y^a+z^a=0 → x^b+y^b+z^b=0 → x^c+y^c+z^c=0 →
      x=0 ∧ y=0 ∧ z=0) ↔ 6 ∣ a*b*c := by
  refine ⟨?_, no_common_zero ap ab bc gcd⟩
  intro h
  by_contra bad
  obtain ⟨x,y,ha,hb,hc⟩ := witnesses ⟨ap,ab,bc,gcd⟩ bad
  exact one_ne_zero (h 1 x y (by simpa only [one_pow] using ha) (by simpa only [one_pow] using hb)
    (by simpa only [one_pow] using hc)).1

/-- Theorem 6.1. The bound holds without a gcd or parity condition.
    For every spacing, equality occurs even under both CKW conditions. -/
theorem theorem_6_1 :
    (∀ a b c : ℕ, 0 < a → a < b → b < c → Mixed a b c →
      ∀ x y : PadicAlgCl 3, ‖x‖ = 1 → ‖y‖ = 1 →
      min (v3 (S x y a)) (min (v3 (S x y b)) (v3 (S x y c))) ≤
        ↑(max (5 / 3 : ℝ) (1 + (spacing a b c : ℝ)))) ∧
    (∀ s : ℕ, ∃ (a b c : ℕ) (x y : PadicAlgCl 3),
      0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1 ∧ 6 ∣ a * b * c ∧
      Mixed a b c ∧ spacing a b c = s ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      min (v3 (S x y a)) (min (v3 (S x y b)) (v3 (S x y c))) =
        ↑(max (5 / 3 : ℝ) (1 + (s : ℝ)))) :=
  ⟨fun _ _ _ ↦ bound, sharpness⟩

end CKW
