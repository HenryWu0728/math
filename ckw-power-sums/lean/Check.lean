import CKW

/-!
Check the statements with no CKW definitions or notation in the specification.
All implicit parameters in the public theorems must be discharged by these inputs.
-/
open MvPolynomial

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℂ)
      [(X 0 ^ a + X 1 ^ a + X 2 ^ a : MvPolynomial (Fin 3) ℂ),
       X 0 ^ b + X 1 ^ b + X 2 ^ b,
       X 0 ^ c + X 1 ^ c + X 2 ^ c] ↔ 6 ∣ a * b * c :=
  CKW.ckw ha hab hbc hg

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) :
    (∀ x y z : ℂ, x^a + y^a + z^a = 0 → x^b + y^b + z^b = 0 →
       x^c + y^c + z^c = 0 → x = 0 ∧ y = 0 ∧ z = 0) ↔ 6 ∣ a * b * c :=
  CKW.ckw_zeros ha hab hbc hg

/-- info: 'CKW.ckw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.ckw

/-- info: 'CKW.ckw_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.ckw_zeros

#print CKW.powerSum
#check CKW.ckw
#check CKW.ckw_zeros
#print axioms CKW.ckw
#print axioms CKW.ckw_zeros

/- The two families are checked separately so their indices cannot silently change. -/
noncomputable section
namespace Specification

open scoped Classical

private def index (a : ℕ) := multiplicity 3 a
private def gap (a b : ℕ) :=
  if index a = index b then multiplicity 3 (b / 3^index b - a / 3^index a) else 0
private def spacing (a b c : ℕ) := max (gap a b) (max (gap a c) (gap b c))
private def val (x : PadicAlgCl 3) : WithTop ℝ :=
  if x = 0 then ⊤ else ↑(Real.log ‖x‖ / Real.log ‖(3 : PadicAlgCl 3)‖)
private def least (x y : PadicAlgCl 3) (a b c : ℕ) :=
  min (val (1+x^a+y^a)) (min (val (1+x^b+y^b)) (val (1+x^c+y^c)))
private def equality (a b c s : ℕ) (x y : PadicAlgCl 3) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1 ∧ 6 ∣ a*b*c ∧
  ¬(index a = index b ∧ index b = index c) ∧ spacing a b c = s ∧
  ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ least x y a b c = ↑(max (5/3 : ℝ) (1+(s:ℝ)))

example : val 3 = 1 := CKW.normal
example : val 0 = ⊤ := by simp [val]

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (mixed : ¬(index a = index b ∧ index b = index c))
    (x y : PadicAlgCl 3) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    least x y a b c ≤ ↑(max (5/3 : ℝ) (1+(spacing a b c : ℝ))) :=
  CKW.theorem_6_1.1 a b c ha hab hbc mixed x y hx hy

example (s : ℕ) : ∃ a b c x y, equality a b c s x y := CKW.theorem_6_1.2 s
example : ∃ x y, equality 3 8 33 0 x y ∧ 1+x^8+y^8=0 := CKW.Sharp.at_zero
example (s : ℕ) (hs : 0 < s) :
    ∃ x y, equality 1 6 (3*(2+3^s)) s x y ∧ 1+x^1+y^1=0 ∧ 1+x^6+y^6=0 :=
  CKW.Sharp.at_positive s hs

end Specification
end

#check CKW.theorem_6_1

/-- info: 'CKW.theorem_6_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.theorem_6_1
#print axioms CKW.theorem_6_1

/-- info: 'CKW.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.bound
#print axioms CKW.bound

/-- info: 'CKW.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.sharpness
#print axioms CKW.sharpness

/-- info: 'CKW.Sharp.at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.Sharp.at_zero
#print axioms CKW.Sharp.at_zero

/-- info: 'CKW.Sharp.at_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.Sharp.at_positive
#print axioms CKW.Sharp.at_positive

/-- info: 'CKW.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.normal
#print axioms CKW.normal
