module

public import MSW.BelowPow

@[expose] public section

/-! The leading direction of the two principal units. -/
noncomputable section
namespace MSW.Place.Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y z l : R} {A B A' B' r : k} {a : ℕ}

omit [CharP k 2] [PerfectRing k 2] in
theorem parameter (hx : D.rd x ≠ 0) :
    ∃ z : R, D.rd z = 0 ∧ x = D.lf (D.rd x)*(1+z) := by
  have hu := (D.un _).mp (show D.rd (D.lf (D.rd x)) ≠ 0 by simpa)
  obtain ⟨t,ht⟩ := hu.dvd (a := x)
  have rt : D.rd t = 1 := by
    have e := congrArg D.rd ht
    rw [map_mul, D.rd_lf] at e
    apply mul_left_cancel₀ hx
    rw [← e, mul_one]
  exact ⟨t-1, by simp [rt], by rw [add_sub_cancel,← ht]⟩

omit [CharP k 2] [PerfectRing k 2] in
theorem reduce (e : 1+x^a+y^a = 0) : 1+D.rd x^a+D.rd y^a = 0 := by
  simpa using congrArg D.rd e

omit [CharP k 2] [PerfectRing k 2] in
theorem unique (h : 1+A+B = 0) (h' : 1+A'+B' = 0)
    (e : A+B*r = 0) (e' : A'+B'*r = 0) : A = A' ∧ B = B' := by
  have hr : r-1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at e
    apply one_ne_zero (α:=k)
    linear_combination h-e
  have b : B = B' := by
    apply mul_right_cancel₀ hr
    linear_combination e-e'-h+h'
  exact ⟨by linear_combination h-h'-b,b⟩

theorem direction (ha : Odd a) (hz : D.rd z = 0)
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
    rw [map_pow,map_pow,← mul_pow,← mul_pow,← ex,← ey]
    exact e
  have base : (2:R) ∣ 1+P+V := by
    apply D.at_two.dvd
    apply D.vanish.mp
    change D.tr D.e (1 + D.lf A + D.lf B) = 0
    rw [map_add, map_add, map_one, D.to_co le_rfl, D.to_co le_rfl,
      ← map_one (D.co (le_refl D.e)), ← map_add, ← map_add]
    rw [show 1 + A + B = 0 from reduce D e, map_zero]
  obtain ⟨u,hu⟩ := first z a
  obtain ⟨v,hv⟩ := first (z*l) a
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
    simpa [W,P,V,A,B,cast_odd k ha,hz] using hw
  · intro h
    have uz : z ≠ 0 := by
      intro he
      rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_dvd_iff] at h
      exact D.at_two.ne h
    have hw : z ∣ W := by
      apply (mul_dvd_mul_iff_left uz).mp
      rw [← sq]
      exact h.trans dv
    have ua : IsUnit (a:R) := (D.un _).mp (by simp [cast_odd k ha])
    apply ua.dvd_mul_left.mp
    change z ∣ (a:R)*(P+V*l)
    have h' := dvd_sub hw (dvd_mul_right z (P*u+V*l^2*v))
    unfold W at h'
    rw [add_sub_cancel_right] at h'
    exact h'

omit [PerfectRing k 2] in
theorem fixed (ha : 1+A+B = 0) (e : A+B*r = 0) {s : ℕ}
    (e' : A+B*r^(2^s) = 0) : A^(2^s) = A ∧ B^(2^s) = B := by
  have f : 1+A^(2^s)+B^(2^s) = 0 := by
    rw [← one_pow (2^s),← add_pow_expChar_pow,← add_pow_expChar_pow,ha,zero_pow (show (2:ℕ)^s ≠ 0 from pow_ne_zero _ (by decide))]
  have g : A^(2^s)+B^(2^s)*r^(2^s) = 0 := by
    rw [← mul_pow,← add_pow_expChar_pow,e,zero_pow (show (2:ℕ)^s ≠ 0 from pow_ne_zero _ (by decide))]
  exact unique f ha g e'

end MSW.Place.Below
