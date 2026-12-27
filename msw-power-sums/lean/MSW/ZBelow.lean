module
public import MSW.ZPower
@[expose] public section
noncomputable section
namespace MSW.Place.Below
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y z l : R} {a : ℤ} {s m : ℕ}

omit [CharP k 2] [PerfectRing k 2] in
theorem zreduce (e : 1+x^a+y^a=0) : 1+D.rd x^a+D.rd y^a=0 := by
  simpa only [map_add,map_one,D.rd_zp,map_zero] using congrArg D.rd e

omit [PerfectRing k 2] in
theorem zlinear (hz : D.rd z = 0) (ho : Odd a) :
    ∃ U, D.rd U = 1 ∧ (1+z)^a = 1+z*U := by
  obtain ⟨r,hr⟩ := D.zfirst hz a
  exact ⟨a+z*r, by simp [hz,zodd_cast_one ho], by rw [hr]; ring⟩

theorem zdirection (ha : Odd a) (hz : D.rd z = 0)
    (ex : x = D.lf (D.rd x)*(1+z)) (ey : y = D.lf (D.rd y)*(1+z*l))
    (e : 1+x^a+y^a = 0) :
    (¬ (2:R) ∣ z → D.rd x^a+D.rd y^a*D.rd l = 0) ∧
    (z^2 ∣ (2:R) → z ∣ D.lf (D.rd x^a) + D.lf (D.rd y^a)*l) := by
  let A := D.rd x^a
  let B := D.rd y^a
  let P := D.lf A
  let V := D.lf B
  have eq : 1+P*(1+z)^a+V*(1+z*l)^a = 0 := by
    unfold P V A B
    rw [D.lf_zp,D.lf_zp,← zp_mul,← zp_mul,← ex,← ey]
    exact e
  have base : (2:R) ∣ 1+P+V := by
    apply D.at_two.dvd
    apply D.vanish.mp
    change D.tr D.e (1 + D.lf A + D.lf B) = 0
    rw [map_add, map_add, map_one, D.to_co le_rfl, D.to_co le_rfl,
      ← map_one (D.co (le_refl D.e)), ← map_add, ← map_add]
    rw [show 1 + A + B = 0 from zreduce D e, map_zero]
  obtain ⟨u,hu⟩ := D.zfirst hz a
  obtain ⟨v,hv⟩ := D.zfirst (z:=z*l) (by simp [hz]) a
  let W := (a:R)*(P+V*l) + z*(P*u+V*l^2*v)
  have dv : (2:R) ∣ z*W := by
    rw [show z*W = -(1+P+V) by
      unfold W
      rw [hu,hv] at eq
      linear_combination eq]
    exact dvd_neg.mpr base
  constructor
  · intro h
    have hw : D.rd W = 0 := by
      by_contra hw
      exact h (((D.un _).mp hw).dvd_mul_right.mp dv)
    simpa [W,P,V,A,B,zodd_cast_one ha,hz] using hw
  · intro h
    have uz : z ≠ 0 := by
      intro he
      rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_dvd_iff] at h
      exact D.at_two.ne h
    have hw : z ∣ W := by
      apply (mul_dvd_mul_iff_left uz).mp
      rw [← sq]
      exact h.trans dv
    have ua : IsUnit (a:R) := (D.un _).mp (by simp [zodd_cast_one ha])
    apply ua.dvd_mul_left.mp
    change z ∣ (a:R)*(P+V*l)
    have h' := dvd_sub hw (dvd_mul_right z (P*u+V*l^2*v))
    unfold W at h'
    rw [add_sub_cancel_right] at h'
    exact h'

theorem zbound (ha : Odd a) (hs : 0 < s) (hm : Odd m)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (hz : D.rd z = 0)
    (ex : x = D.lf (D.rd x)*(1+z)) (ey : y = D.lf (D.rd y)*(1+z*l))
    (rx : D.rd x^(2^s*m) = 1) (ry : D.rd y^(2^s*m) = 1)
    (ea : 1+x^a+y^a = 0) (en : 1+x^(a+(2^s*m:ℕ))+y^(a+(2^s*m:ℕ)) = 0) :
    ¬ z^(2^s) ∣ (2:R) := by
  intro dv
  have nz : z ≠ 0 := by
    intro he
    rw [he,zero_pow (pow_ne_zero s (by decide : (2:ℕ) ≠ 0)), zero_dvd_iff] at dv
    exact D.at_two.ne dv
  obtain ⟨U,hu,eu⟩ := zlinear D hz ha
  obtain ⟨W,hw,ew⟩ := zlinear D (show D.rd (z*l) = 0 by simp [hz]) ha
  obtain ⟨E,he,ee⟩ := shallow D hs hm hz dv 1
  obtain ⟨F,hf,ef⟩ := shallow D hs hm hz dv l
  rw [mul_one,one_pow] at ee
  let P := D.lf (D.rd x^a)
  let V := D.lf (D.rd y^a)
  have px : x^a = P*(1+z*U) := by rw [ex,zp_mul,eu]; simp [P,D.lf_zp]
  have vy : y^a = V*(1+z*l*W) := by rw [ey,zp_mul,ew]; simp [V,D.lf_zp]
  have nx : x^(2^s*m) = 1+z^(2^s)*(1+z*E) := by
    rw [ex,mul_pow,← map_pow,rx,map_one,one_mul,ee]
  have ny : y^(2^s*m) = 1+z^(2^s)*(l^(2^s)+z*F) := by
    rw [ey,mul_pow,← map_pow,ry,map_one,one_mul,ef]
  have dl := (zdirection D ha hz ex ey ea).2 ((pow_dvd_pow z (succPow hs)).trans dv)
  apply impossible D hs hz dv (P:=P) (V:=V) (by simpa [P] using zpow_ne_zero a hx)
    (by simpa [V] using zpow_ne_zero a hy) (by simp [P]) (by simp [V])
    (by simpa [P,V] using zreduce D ea) dl hu hw he hf
  apply mul_left_cancel₀ (pow_ne_zero (2^s) nz)
  rw [zp_add ((D.un _).mp hx),zp_add ((D.un _).mp hy),zp_nat,zp_nat,nx,ny,px,vy] at en
  rw [px,vy] at ea
  linear_combination en-ea

end MSW.Place.Below

