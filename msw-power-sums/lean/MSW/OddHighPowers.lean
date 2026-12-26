module

public import MSW.OddHighSwitch

@[expose] public section

/-! Normalized finite differences for the conjugate system.
The factor 4t measures twice the gap between the two odd indices.
All errors after division by this factor are explicit multiples of four.
-/
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]

omit [IsDomain R] in
private theorem first_order (w t : R) (n : ℕ) :
    ∃ z, (1+4*t*w)^n = 1+4*t*(n*w+4*z) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨z,e⟩ := ih
    refine ⟨z+t*w*(n*w+4*z),?_⟩
    rw [pow_succ,e,Nat.cast_succ]
    ring

include D in
theorem normalized_delta (w t : R) (ht : (2:R) ∣ t) (n : ℕ) :
    ∃ z, (1+4*t*w)^n = 1+4*t*n*(w+4*z) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · subst n; exact ⟨0,by simp⟩
    rcases Nat.even_or_odd n with ⟨s,rfl⟩|hn
    · obtain ⟨u,e⟩ := ih s (by omega)
      obtain ⟨v,f⟩ := ht
      refine ⟨u+v*s*(w+4*u)^2,?_⟩
      rw [pow_add,e,Nat.cast_add,f]
      ring
    obtain ⟨u,e⟩ := first_order w t n
    have unit : IsUnit (n:R) := (D.un _).mp (by rw [map_natCast,odd_cast_one hn]; exact one_ne_zero)
    obtain ⟨v,rfl⟩ := (show (n:R) ∣ u from unit.dvd)
    exact ⟨v,by rw [e]; ring⟩

def highZ (L : R) := H L+2*H L^2

variable {u U v V L M : R} {t m j s n : ℕ}

include D in
theorem normalized_even (e : u=1+2*L) (hs : Even s) :
    ∃ z, u^(2*s)=1+4*s*(highZ L+4*z) := by
  obtain ⟨z,g⟩ := D.normalized_pow (H L) s
  obtain ⟨q,hq⟩ := hs
  refine ⟨((q:R)-1)*H L^2+2*z,?_⟩
  rw [e,pow_mul,show (1+2*L)^2=1+4*H L by unfold H; ring,g,hq,Nat.cast_add]
  unfold highZ
  ring

omit [IsDomain R] in
private theorem two_cast (ht : Even t) : (2:R) ∣ (t:R) := by
  obtain ⟨b,rfl⟩ := ht
  rw [Nat.cast_add,←two_mul]
  exact dvd_mul_right _ _

theorem high_powers (e : u=1+2*L) (ht : Even t) (hs : Even s)
    (hu : D.rd u=1) (hU : 4*(t:R) ∣ U-u) (hj : j=m+2*t) (hn : n=2*s) :
    ∃ w p q r, U^n-u^n = 4*t*n*(w+4*r) ∧
      U^m-u^j = 4*t*(u^m*(m*w-highZ L)+4*p) ∧
      U^j-u^m = 4*t*(u^m*(m*w+highZ L)+4*q) := by
  obtain ⟨z,hz⟩ := hU
  have un : IsUnit u := (D.un _).mp (by rw [hu]; exact one_ne_zero)
  obtain ⟨w,rfl⟩ := (show u ∣ z from un.dvd)
  have uw : U=u*(1+4*t*w) := by linear_combination hz
  obtain ⟨b,be⟩ := D.normalized_even e hs
  rw [←hn] at be
  obtain ⟨c,ce⟩ := D.normalized_even e ht
  obtain ⟨g,gn⟩ := D.normalized_delta w (t:R) (two_cast ht) n
  obtain ⟨i,im⟩ := first_order w (t:R) m
  obtain ⟨k,kj⟩ := first_order w (t:R) j
  obtain ⟨a,ha⟩ := (two_cast ht : (2:R) ∣ (t:R))
  have jm : (j:R)=m+4*a := by rw [hj]; push_cast; rw [ha]; ring
  have uj : u^j=u^m*(1+4*t*(highZ L+4*c)) := by rw [hj,pow_add,ce]
  refine ⟨w,u^m*(i-c),u^m*(c+a*w+k+t*(highZ L+4*c)*(j*w+4*k)),
    g+s*(highZ L+4*b)*(w+4*g),?_,?_,?_⟩
  · rw [uw,mul_pow,gn,be]
    ring
  · rw [uw,mul_pow,im,uj]
    ring
  · rw [uw,mul_pow,kj,uj,jm]
    ring

include D in
theorem high_even_relation [CharZero R]
    {A B : R} (e : u=1+2*L) (f : v=1+2*M) (hs : Even s) (sp : s ≠ 0)
    (z : Pwr A B u v (2*s) = 0) (c : 1+A+B=0) :
    (4:R) ∣ A*highZ L+B*highZ M := by
  obtain ⟨i,hi⟩ := D.normalized_even e hs
  obtain ⟨j,hj⟩ := D.normalized_even f hs
  unfold Pwr at z
  rw [hi,hj] at z
  refine ⟨-(A*i+B*j),?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:R) ≠ 0) (Nat.cast_ne_zero.mpr sp))
  linear_combination z-c

end MSW.Place
