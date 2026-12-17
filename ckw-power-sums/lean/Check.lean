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

