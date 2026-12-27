module

public import MSW.ZOddHighSwitch

@[expose] public section

/-! Normalized finite differences for the conjugate system.
The factor 4t measures twice the gap between the two odd indices.
All errors after division by this factor are explicit multiples of four.
-/
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]

include D in
private theorem zfirst_order (w t : R) (n : ℤ) :
    ∃ z, (1+4*t*w)^n = 1+4*t*(n*w+4*z) := by
  have h4 : (4:k) = 0 := by grind
  obtain ⟨u,e⟩ := D.zfirst (z:=4*t*w) (by simp [map_ofNat,h4]) n
  exact ⟨t*w^2*u,by linear_combination e⟩

include D in
theorem normalized_zdelta (w t : R) (ht : (2:R) ∣ t) (n : ℤ) :
    ∃ z, (1+4*t*w)^n = 1+4*t*n*(w+4*z) := by
  obtain ⟨i,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [zp_nat,Int.cast_natCast]
    exact D.normalized_delta w t ht i
  obtain ⟨u,e⟩ := D.normalized_delta w t ht i
  have un : IsUnit (1+4*t*w) := by
    rw [show 1+4*t*w=1+2*(2*t*w) by ring]
    exact D.ztwo_unit _
  obtain ⟨v,g⟩ := (show (1+4*t*w)^i ∣ u-t*i*w*(w+4*u) from (un.pow _).dvd)
  refine ⟨v,?_⟩
  apply (un.pow i).mul_left_cancel
  have tor : (1+4*t*w)^i * (1+4*t*w)^(-(i:ℤ))=1 := by
    rw [←zp_nat,←zp_add un,add_neg_cancel]
    exact (zp_nat _ 0).trans (pow_zero _)
  rw [tor,Int.cast_neg,Int.cast_natCast]
  rw [e] at g ⊢
  linear_combination -16*t*(i:R)*g

variable {u U v V L M : R} {t m j s n : ℤ}

include D in
theorem normalized_zeven (e : u=1+2*L) (hs : Even s) :
    ∃ z, u^(2*s)=1+4*s*(highZ L+4*z) := by
  obtain ⟨z,g⟩ := D.normalized_zpow (H L) s
  obtain ⟨q,hq⟩ := hs
  refine ⟨((q:R)-1)*H L^2+2*z,?_⟩
  rw [e,zpow_twice,show (1+2*L)^2=1+4*H L by unfold H; ring,g,hq,Int.cast_add]
  unfold highZ
  ring

omit [IsDomain R] in
private theorem ztwo_cast (ht : Even t) : (2:R) ∣ (t:R) := by
  obtain ⟨b,rfl⟩ := ht
  rw [Int.cast_add,←two_mul]
  exact dvd_mul_right _ _

theorem zhigh_powers (e : u=1+2*L) (ht : Even t) (hs : Even s)
    (hu : D.rd u=1) (hU : 4*(t:R) ∣ U-u) (hj : j=m+2*t) (hn : n=2*s) :
    ∃ w p q r, U^n-u^n = 4*t*n*(w+4*r) ∧
      U^m-u^j = 4*t*(u^m*(m*w-highZ L)+4*p) ∧
      U^j-u^m = 4*t*(u^m*(m*w+highZ L)+4*q) := by
  obtain ⟨z,hz⟩ := hU
  have un : IsUnit u := (D.un _).mp (by rw [hu]; exact one_ne_zero)
  obtain ⟨w,rfl⟩ := (show u ∣ z from un.dvd)
  have uw : U=u*(1+4*t*w) := by linear_combination hz
  obtain ⟨b,be⟩ := D.normalized_zeven e hs
  rw [←hn] at be
  obtain ⟨c,ce⟩ := D.normalized_zeven e ht
  obtain ⟨g,gn⟩ := D.normalized_zdelta w (t:R) (ztwo_cast ht) n
  obtain ⟨i,im⟩ := D.zfirst_order w (t:R) m
  obtain ⟨k,kj⟩ := D.zfirst_order w (t:R) j
  obtain ⟨a,ha⟩ := (ztwo_cast ht : (2:R) ∣ (t:R))
  have jm : (j:R)=m+4*a := by rw [hj]; push_cast; rw [ha]; ring
  have uj : u^j=u^m*(1+4*t*(highZ L+4*c)) := by rw [hj,zp_add un,ce]
  refine ⟨w,u^m*(i-c),u^m*(c+a*w+k+t*(highZ L+4*c)*(j*w+4*k)),
    g+s*(highZ L+4*b)*(w+4*g),?_,?_,?_⟩
  · rw [uw,zp_mul,gn,be]
    ring
  · rw [uw,zp_mul,im,uj]
    ring
  · rw [uw,zp_mul,kj,uj,jm]
    ring

include D in
theorem zhigh_even_relation [CharZero R]
    {A B : R} (e : u=1+2*L) (f : v=1+2*M) (hs : Even s) (sp : s ≠ 0)
    (z : ZPwr A B u v (2*s) = 0) (c : 1+A+B=0) :
    (4:R) ∣ A*highZ L+B*highZ M := by
  obtain ⟨i,hi⟩ := D.normalized_zeven e hs
  obtain ⟨j,hj⟩ := D.normalized_zeven f hs
  unfold ZPwr at z
  rw [hi,hj] at z
  refine ⟨-(A*i+B*j),?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:R) ≠ 0) (Int.cast_ne_zero.mpr sp))
  linear_combination z-c

end MSW.Place
