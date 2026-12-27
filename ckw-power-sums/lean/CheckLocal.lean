import CKW.Theorem12

/-! Standalone specification of Theorem 1.2. No other CKW entry point
or MSW theorem is required. The indices can be given in any order. -/

noncomputable section
namespace LocalSpecification
open scoped Classical

private def val (z : PadicAlgCl 3) : WithTop ℝ :=
  if z = 0 then ⊤ else ↑(Real.log ‖z‖ / Real.log ‖(3 : PadicAlgCl 3)‖)

example (x : PadicAlgCl 3) : val x = 0 ↔ ‖x‖ = 1 := CKW.v3_zero_iff x
example (n : ℕ) (hn : 0 < n) : val n = ↑(multiplicity 3 n : ℝ) := CKW.v3_natCast hn

variable (x y : PadicAlgCl 3) (a b c : ℕ)
  (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
  (ha : 1+x^a+y^a = 0) (hb : 1+x^b+y^b = 0) (hc : 1+x^c+y^c = 0)
include ap bp cp ab ac bc ha hb hc

example (hx : val x = 0) (hy : val y = 0) :
    val a = val b ∧ val b = val c :=
  CKW.theorem_1_2 hx hy ap bp cp ab ac bc ha hb hc

example (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    multiplicity 3 a = multiplicity 3 b ∧ multiplicity 3 b = multiplicity 3 c :=
  CKW.equal_unit_indices hx hy ap bp cp ab ac bc ha hb hc

end LocalSpecification
end

#check CKW.theorem_1_2
#check CKW.equal_unit_indices

/-- info: 'CKW.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.theorem_1_2
#print axioms CKW.theorem_1_2

/-- info: 'CKW.equal_unit_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.equal_unit_indices
#print axioms CKW.equal_unit_indices
