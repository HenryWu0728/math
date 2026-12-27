import MSW.Corollary63

/-! Standalone statement checks for the two 3-adic lifting questions. -/
noncomputable section
namespace CorollarySpecification
open scoped NNReal Classical

private abbrev K := PadicAlgCl 3
private abbrev R := (Valued.v (R:=K) (Γ₀:=ℝ≥0)).valuationSubring
private abbrev k := IsLocalRing.ResidueField R
private abbrev res : R →+* k := IsLocalRing.residue R

private def val (x : K) : WithTop ℝ :=
  if x = 0 then ⊤ else ↑(Real.log ‖x‖ / Real.log ‖(3 : K)‖)

private def line (j : ℕ) (x y : k) : Set (k × k) :=
  {p | (j:k)*x^(j-1)*(p.1-x) + (j:k)*y^(j-1)*(p.2-y) = 0}

variable {a b c : ℕ} (ha : 0 < a) (ab : a < b) (bc : b < c) (hg : (a.gcd b).gcd c = 1)
include ha ab bc hg

example (oa : Odd a) (ob : Odd b) (oc : Odd c) :
    ¬ ∃ x u : K, x ≠ 0 ∧ 0 < val x ∧
      u^a = 1+x^a ∧ u^b = 1+x^b ∧ u^c = 1+x^c :=
  (MSW.corollary_6_3 ha ab bc hg).1 oa ob oc

example (h3 : ¬3 ∣ a*b*c) (x y : R) (hx : val x = 0) (hy : val y = 0)
    (za : 1+x^a+y^a = 0) (zb : 1+x^b+y^b = 0) (zc : 1+x^c+y^c = 0) :
    x^3 = 1 ∧ x ≠ 1 ∧ y = x^2 ∧ y^3 = 1 ∧ y ≠ 1 ∧ x ≠ y ∧
    res x = 1 ∧ res y = 1 ∧
    ∀ j : ℕ, (j = a ∨ j = b ∨ j = c) →
      line j (res x) (res y) = {p : k × k | p.1 + p.2 = 2} := by
  have unit (z : R) (h : val z = 0) : IsUnit z :=
    (IsLocalRing.residue_ne_zero_iff_isUnit z).mp
      ((CKW.Profile.rd_ne z).mpr (NNReal.eq ((CKW.v3_zero_iff _).mp h)))
  simpa only [line,MSW.tangent_eq] using
    (MSW.corollary_6_3 ha ab bc hg).2 h3 x y (unit x hx) (unit y hy) za zb zc

example (h3 : ¬3 ∣ a*b*c) (ξ η : k)
    (h : line a ξ η ≠ line b ξ η ∧ line a ξ η ≠ line c ξ η ∧ line b ξ η ≠ line c ξ η) :
    ¬ ∃ x y : R, IsUnit x ∧ IsUnit y ∧ res x = ξ ∧ res y = η ∧
      1+x^a+y^a = 0 ∧ 1+x^b+y^b = 0 ∧ 1+x^c+y^c = 0 :=
  MSW.no_distinct_tangent_lift ha ab bc hg h3 ξ η (by simpa only [MSW.tangent_eq,line] using h)

end CorollarySpecification
end

#check MSW.corollary_6_3

/-- info: 'MSW.corollary_6_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.corollary_6_3
#print axioms MSW.corollary_6_3

/-- info: 'MSW.corollary_6_3_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.corollary_6_3_i
#print axioms MSW.corollary_6_3_i

/-- info: 'MSW.corollary_6_3_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.corollary_6_3_ii
#print axioms MSW.corollary_6_3_ii

/-- info: 'MSW.no_distinct_tangent_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.no_distinct_tangent_lift
#print axioms MSW.no_distinct_tangent_lift
