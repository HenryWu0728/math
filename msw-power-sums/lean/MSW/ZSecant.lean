module
public import MSW.ZPower
@[expose] public section
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k)

theorem zodd_secant {x X : R} (h : D.rd x = D.rd X) (j : ℤ) :
    ∃ u, x^j-X^j = (x-X)*u ∧ D.rd x * D.rd u = (j:k)*D.rd x^j := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg j
  · rw [zp_nat,zp_nat,Int.cast_natCast,zpow_natCast]
    exact D.odd_secant h n
  by_cases z : D.rd x = 0
  · have hx : ¬ IsUnit x := mt (D.un x).mpr (by simp [z])
    have hX : ¬ IsUnit X := mt (D.un X).mpr (by simp [←h,z])
    refine ⟨0,by rw [zp_neg_nat,zp_neg_nat,Ring.inverse_non_unit _ hx,
      Ring.inverse_non_unit _ hX,sub_self,mul_zero],?_⟩
    rw [zpow_neg,zpow_natCast]
    cases n <;> simp [z]
  have ux := (D.un _).mp z
  have uX := (D.un _).mp (h.symm.trans_ne z)
  have inv (x : R) (u : IsUnit x) : D.rd (Ring.inverse x) = (D.rd x)⁻¹ := by
    rw [u.map_ringInverse D.rd,Ring.inverse_eq_inv]
  obtain ⟨u,e,d⟩ := D.odd_secant (show D.rd (Ring.inverse x) = D.rd (Ring.inverse X)
    by rw [inv x ux,inv X uX,h]) n
  refine ⟨-Ring.inverse x*Ring.inverse X*u,?_,?_⟩
  · rw [zp_neg_nat,zp_neg_nat,e]
    linear_combination Ring.inverse X*u*Ring.mul_inverse_cancel x ux -
      Ring.inverse x*u*Ring.mul_inverse_cancel X uX
  rw [map_mul,map_mul,map_neg,inv _ ux,inv _ uX,←h,Int.cast_neg,Int.cast_natCast,
    zpow_neg,zpow_natCast,←inv_pow]
  rw [inv _ ux] at d
  rw [neg_mul (n:k),←d]
  field_simp

variable [CharP k 2]
theorem zodd_solve {m n : ℤ} (hm : Odd m) (hn : Odd n) {x y X Y : R}
    (rx : D.rd x = D.rd X) (ry : D.rd y = D.rd Y)
    (zm : ZS x y m = 0) (zn : ZS x y n = 0)
    (ne : D.rd x ^ m ≠ D.rd x ^ n) :
    ∃ u v r s, x-X = u*ZS X Y m + v*ZS X Y n ∧ y-Y = r*ZS X Y m + s*ZS X Y n := by
  obtain ⟨a,ea,ra⟩ := D.zodd_secant rx m
  obtain ⟨b,eb,rb⟩ := D.zodd_secant ry m
  obtain ⟨c,ec,rc⟩ := D.zodd_secant rx n
  obtain ⟨d,ed,rd⟩ := D.zodd_secant ry n
  rw [zodd_cast_one hm,one_mul] at ra rb
  rw [zodd_cast_one hn,one_mul] at rc rd
  have det : D.rd (a*d-b*c) ≠ 0 := by
    intro h'
    rw [map_sub,map_mul,map_mul] at h'
    apply ne
    have t : D.rd x ^ m * D.rd y ^ n - D.rd y ^ m * D.rd x ^ n = 0 := by
      rw [←ra,←rb,←rc,←rd]
      linear_combination D.rd x * D.rd y * h'
    linear_combination t + D.rd x ^ n * D.zsum zm - D.rd x ^ m * D.zsum zn
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp ((D.un _).mp det)
  refine ⟨-d*z,b*z,c*z,-a*z,?_,?_⟩
  · unfold ZS at *
    linear_combination d*z*(zm-ea-eb) - b*z*(zn-ec-ed) + (x-X)*hz
  · unfold ZS at *
    linear_combination a*z*(zn-ec-ed) - c*z*(zm-ea-eb) + (y-Y)*hz

/-- Uniqueness at a transverse residue point for two odd indices. -/
theorem zodd_unique {m n : ℤ} (hm : Odd m) (hn : Odd n) {x y X Y : R}
    (rx : D.rd x = D.rd X) (ry : D.rd y = D.rd Y)
    (zm : ZS x y m = 0) (zn : ZS x y n = 0)
    (wm : ZS X Y m = 0) (wn : ZS X Y n = 0)
    (ne : D.rd x ^ m ≠ D.rd x ^ n) : x = X ∧ y = Y := by
  obtain ⟨u,v,r,s,h,g⟩ := D.zodd_solve hm hn rx ry zm zn ne
  simp only [wm,wn,mul_zero,add_zero,sub_eq_zero] at h g
  exact ⟨h,g⟩


end MSW.Place
