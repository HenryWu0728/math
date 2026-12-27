import MSW

/-!
An independent specification, expanded entirely in ordinary complex arithmetic.
The two displayed alternatives use the representatives [1 : ω : ω²] and
[1 : ω² : ω]. Normalizing at z instead of x simply cycles their coordinates.
-/

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (ω : ℂ) (hω : ω^3 = 1) (nw : ω ≠ 1)
    (x y z : ℂ) (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (x^a + y^a + z^a = 0 ∧ x^b + y^b + z^b = 0 ∧ x^c + y^c + z^c = 0) ↔
    (¬ 2 ∣ a*b*c ∧ ((x = 0 ∧ y+z = 0) ∨ (y = 0 ∧ x+z = 0) ∨ (z = 0 ∧ x+y = 0))) ∨
    (¬ 3 ∣ a*b*c ∧ ((x = z*ω ∧ y = z*ω^2) ∨ (x = z*ω^2 ∧ y = z*ω))) :=
  MSW.conjecture12 ha hab hbc hg ω hω nw x y z nz

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (x y z : ℂ) (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (x^a + y^a + z^a = 0 ∧ x^b + y^b + z^b = 0 ∧ x^c + y^c + z^c = 0) ↔
    (¬ 2 ∣ a*b*c ∧ ((x = 0 ∧ y+z = 0) ∨ (y = 0 ∧ x+z = 0) ∨ (z = 0 ∧ x+y = 0))) ∨
    (¬ 3 ∣ a*b*c ∧ ∃ ω : ℂ, ω^3 = 1 ∧ ω ≠ 1 ∧ x = z*ω ∧ y = z*ω^2) :=
  MSW.classification ha hab hbc hg x y z nz

/-- info: 'MSW.conjecture12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.conjecture12

/-- info: 'MSW.classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.classification

/-! The signed specification uses mathlib's finite-order predicate. The
extended cardinal of an infinite set is greater than every natural number. -/

example (X Y Z : ℂ) (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (nt : ¬ IsOfFinOrder (X/Y) ∨ ¬ IsOfFinOrder (Y/Z) ∨ ¬ IsOfFinOrder (X/Z)) :
    {j : ℤ | X^j + Y^j + Z^j = 0}.encard ≤ 2 := by
  simp only [isOfFinOrder_iff_pow_eq_one] at nt
  exact MSW.theorem_1_2 hX hY hZ nt

example : ∃ X Y Z : ℂ, X ≠ 0 ∧ Y ≠ 0 ∧ Z ≠ 0 ∧ X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
    X^3 + X - 1 = 0 ∧ Y^3 + Y - 1 = 0 ∧ Z^3 + Z - 1 = 0 ∧
    (¬ IsOfFinOrder (X/Y) ∨ ¬ IsOfFinOrder (Y/Z) ∨ ¬ IsOfFinOrder (X/Z)) ∧
    {j : ℤ | X^j + Y^j + Z^j = 0} = {1,11} ∧
    {j : ℤ | X^j + Y^j + Z^j = 0}.encard = 2 := by
  simp only [isOfFinOrder_iff_pow_eq_one]
  exact MSW.sharpness

/-- info: 'MSW.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.theorem_1_2

/-- info: 'MSW.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.sharpness
