module

public import MSW.OddEightObstruction

@[expose] public section

/-! The two power equations expressed in terms of a normalized trace. -/
noncomputable section
namespace MSW.Place.Eight
variable {R k : Type*} [CommRing R] {a b c z : R}

private theorem even_term {a : R} (h : (4:R) ∣ a^28-1)
    {d v : ℕ} (e : 2*(v:R)=d*((d:R)-1)) :
    ∃ f, a^(6+28*d)=a^6+d*(a^34-a^6)+v*(a^62-2*a^34+a^6)+32*f := by
  obtain ⟨u,g⟩ := even_expand h e
  refine ⟨a^6*u,?_⟩
  rw [pow_add,pow_mul,g]
  ring

theorem trace_even (ha : (4:R) ∣ a^28-1) (hb : (4:R) ∣ b^28-1) (hc : (4:R) ∣ c^28-1)
    {d v : ℕ} (e : 2*(v:R)=d*((d:R)-1)) (h : (32:R) ∣ trc a b c (6+28*d)) :
    (32:R) ∣ P a b c+d*Q a b c+v*T a b c := by
  obtain ⟨u,eu⟩ := even_term ha e
  obtain ⟨w,ew⟩ := even_term hb e
  obtain ⟨f,ef⟩ := even_term hc e
  obtain ⟨s,es⟩ := h
  unfold trc at es
  refine ⟨s-u-w-f,?_⟩
  unfold P Q T trc
  linear_combination es-eu-ew-ef

variable [IsDomain R] [Field k] (D : Place R k) [CharP k 2]

include D in
private theorem odd_term (h : (4:R) ∣ a^28-1) (r : ℕ) :
    ∃ t, 2*((a-1)*a^(28*r)-(a-1)) = r*(2*(a^29-a^28)-2*(a-1) +
      ((r:R)-1)*(a^57-a^56-2*(a^29-a^28)+(a-1))+128*t) := by
  obtain ⟨u,e⟩ := odd_expand D h r
  refine ⟨(a-1)*u,?_⟩
  rw [pow_mul]
  linear_combination (a-1)*e

include D in
theorem trace_odd [CharZero R] (ha : (4:R) ∣ a^28-1) (hb : (4:R) ∣ b^28-1)
    (hc : (4:R) ∣ c^28-1) (g : Cubic a b c z) {r : ℕ} (rp : r ≠ 0)
    (h : 64*(r:R) ∣ (a-1)*a^(28*r)+(b-1)*b^(28*r)+(c-1)*c^(28*r)) :
    (128:R) ∣ 2*A a b c+((r:R)-1)*B a b c := by
  obtain ⟨t,et⟩ := h
  obtain ⟨u,eu⟩ := odd_term D ha r
  obtain ⟨v,ev⟩ := odd_term D hb r
  obtain ⟨w,ew⟩ := odd_term D hc r
  refine ⟨t-u-v-w,?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr rp : (r:R) ≠ 0)
  unfold B A trc
  linear_combination 2*et-eu-ev-ew-(2-2*r+r*((r:R)-1))*g.s

variable {x y J : R}

omit [IsDomain R] in
private theorem cubic (sum : 1+x+y=0) (prod : x*y*J=1) :
    ∃ z, Cubic (x^3*J) (y^3*J) J z := by
  refine ⟨x^3*J*(y^3*J)+y^3*J*J+J*(x^3*J)-4,?_,?_,?_⟩
  · linear_combination J*((x+y)^2-(x+y)+1-3*x*y)*sum + 3*prod
  · ring
  · rw [show x^3*J*(y^3*J)*J=(x*y*J)^3 by ring,prod,one_pow]

omit [IsDomain R] in
theorem scaled_even (J : R) (d : ℕ) (h : (32:R) ∣ S x y (18+84*d)) :
    (32:R) ∣ trc (x^3*J) (y^3*J) J (6+28*d) := by
  unfold trc
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,show 3*(6+28*d)=18+84*d by omega]
  convert dvd_mul_of_dvd_left h (J^(6+28*d)) using 1
  unfold S
  ring

omit [IsDomain R] in
theorem scaled_odd (sum : 1+x+y=0) (prod : x*y*J=1) (r : ℕ)
    (h : 64*(r:R) ∣ S x y (1+84*r)) :
    64*(r:R) ∣ (x^3*J-1)*(x^3*J)^(28*r)+(y^3*J-1)*(y^3*J)^(28*r)+(J-1)*J^(28*r) := by
  have e : x^3*J-1=(J-1)*x := by linear_combination J*x*(x-1)*sum+(1-x)*prod
  have f : y^3*J-1=(J-1)*y := by linear_combination J*y*(y-1)*sum+(1-y)*prod
  rw [e,f,mul_pow,mul_pow,←pow_mul,←pow_mul,show 3*(28*r)=84*r by omega]
  convert dvd_mul_of_dvd_left h ((J-1)*J^(28*r)) using 1
  unfold S
  rw [pow_add,pow_add,pow_one,pow_one]
  ring

theorem scaled_cubic (sum : 1+x+y=0) (prod : x*y*J=1)
    (dc : (D.rd x*D.rd y)^2=(1+D.rd x*D.rd y)^3) :
    ∃ z, Cubic (x^3*J) (y^3*J) J z ∧ D.rd z=0 := by
  obtain ⟨z,g⟩ := cubic sum prod
  refine ⟨z,g,?_⟩
  have h := congrArg D.rd g.p
  have s := congrArg D.rd sum
  have p := congrArg D.rd prod
  simp only [map_add,map_mul,map_pow,map_one,map_zero,map_ofNat] at h s p
  grind

end MSW.Place.Eight
