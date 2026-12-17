module

public import CKW.Roots

@[expose] public section

noncomputable section
namespace CKW.Sharp
open IsUltrametricDist

lemma unit_of_norm {b : O} (h : ‖inc b‖ = 1) : IsUnit b := by
  have hb : inc b ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  let w : O := ⟨(inc b)⁻¹, by change ‖(inc b)⁻¹‖ ≤ 1; rw [norm_inv,h,inv_one]⟩
  exact isUnit_iff_exists_inv.mpr ⟨w,Subtype.ext (mul_inv_cancel₀ hb)⟩

/-- Of the two square roots, choose the sign prescribed modulo 3. -/
lemma sqrt_near {a b : O} (hb : IsUnit b) (h : (3:O) ∣ a-b^2) :
    ∃ x : O, x^2=a ∧ (3:O) ∣ x-b := by
  obtain ⟨x,hx⟩ := sqrt_integral a
  have unit : IsUnit ((b+x)+(b-x)) := by
    rw [show (b+x)+(b-x)=2*b by ring]
    exact (unit_of_norm (by rw [map_ofNat,norm_two])).mul hb
  have hd : (3:O) ∣ (b+x)*(b-x) := by
    rw [show (b+x)*(b-x)=b^2-x^2 by ring,hx]
    exact dvd_sub_comm.mp h
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add unit with hu|hu
  · exact ⟨x,hx,dvd_sub_comm.mp (hu.dvd_mul_left.mp hd)⟩
  · refine ⟨-x,by rw [neg_sq,hx],?_⟩
    rw [show -x-b = -(b+x) by ring]
    exact dvd_neg.mpr (hu.dvd_mul_right.mp hd)

/-- Lift an eighth power modulo 3 to an exact eighth power in the same class.
    Cubes of the two representatives then agree modulo 9. -/
lemma eighth_near {a b : O} (hb : ‖inc b‖=1) (h : (3:O) ∣ a-b^8) :
    ∃ x : O, ‖inc x‖=1 ∧ x^8=a ∧ (9:O) ∣ x^3-b^3 := by
  have u := unit_of_norm hb
  rw [show 8=4*2 by decide,pow_mul] at h
  obtain ⟨r,hr,dr⟩ := sqrt_near (u.pow 4) h
  rw [show 4=2*2 by decide,pow_mul] at dr
  obtain ⟨z,hz,dz⟩ := sqrt_near (u.pow 2) dr
  obtain ⟨x,hx,k,hk⟩ := sqrt_near u dz
  refine ⟨x,?_,?_,?_⟩
  · have hn := div_bound (x:=3) (y:=x-b) ⟨k,hk⟩
    rw [map_ofNat,three_norm] at hn
    have hh := norm_add_le_max (inc x) (-(inc (x-b)))
    rw [norm_neg,map_sub,neg_sub,add_sub_cancel,hb] at hh
    rw [map_sub] at hn
    exact le_antisymm (integral x) ((le_max_iff.mp hh).resolve_right (by linarith))
  · rw [show 8=2*2*2 by decide,pow_mul,pow_mul,hx,hz,hr]
  · rw [sub_eq_iff_eq_add.mp hk]
    exact ⟨3*k^3+3*k^2*b+k*b^2,by ring⟩

end CKW.Sharp

