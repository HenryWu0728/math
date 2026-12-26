module

public import MSW.BelowCycloTools

@[expose] public section
noncomputable section
namespace MSW.Place.Double

section Algebra
variable {J : Type*} [CommRing J] [CharP J 2] {m d s r : ℕ}

def Linear (u T a : J) := ∀ d : ℕ, Odd d → ∃ w, u^d = 1+a*T+T^2*w

lemma linear {u T a : J} (hm : Odd m) (hu : T ∣ u-1) (he : u^m = 1+a*T) :
    Linear u T a := by
  obtain ⟨w,hw⟩ := hu
  have hl (d : ℕ) (hd : Odd d) : ∃ z, u^d = 1+T*w+T^2*z := by
    obtain ⟨z,hz⟩ := Below.first (T*w) d
    have hd' : (d:J)=1 := by
      obtain ⟨j,rfl⟩ := hd
      rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero J 2, zero_mul, zero_add, Nat.cast_one]
    exact ⟨w^2*z,by rw [show u=1+T*w by linear_combination hw,hz,hd'];ring⟩
  intro d hd
  obtain ⟨z,hz⟩ := hl m hm
  obtain ⟨r,hr⟩ := hl d hd
  exact ⟨r-z,by linear_combination hr - hz + he⟩

lemma expandAux {u T a : J} (h : Linear u T a) (hm : Odd m) (hr : Odd r) (hs : 0<s) :
    ∃ z : J, u^(m+2^s*r)-u^m = T^(2^s)*(a^(2^s)+T*a^(2^s+1)+T^2*z) := by
  obtain ⟨w,hw⟩ := h _ hm
  obtain ⟨z,hz⟩ := h _ hr
  have hf : u^(2^s*r)-1 = T^(2^s)*(a^(2^s)+T^2*(T^(2^s-2)*z^(2^s))) := by
    rw [mul_comm (2^s) r,pow_mul,hz,add_pow_expChar_pow,add_pow_expChar_pow,
      one_pow, mul_pow, mul_pow, ← mul_assoc (T^2) (T^(2^s-2)), ← pow_add,
      Nat.add_sub_of_le (Below.succPow hs), ← pow_mul, Nat.mul_comm 2, pow_mul]
    ring
  refine ⟨w*a^(2^s)+u^m*(T^(2^s-2)*z^(2^s)),?_⟩
  rw [pow_add, pow_succ a]
  linear_combination u^m * hf + T^(2^s)*a^(2^s)*hw

lemma expand {u T a : J} (h : Linear u T a) (hm : Odd m) (hd : Odd d)
    (hr : Odd r) (hs : 0<s) (he : d=m+2^s*r ∨ m=d+2^s*r) :
    ∃ z : J, u^d-u^m = T^(2^s)*(a^(2^s)+T*a^(2^s+1)+T^2*z) := by
  rcases he with rfl|rfl
  · exact expandAux h hm hr hs
  · rw [CharTwo.sub_eq_add,add_comm,← CharTwo.sub_eq_add]
    exact expandAux h hd hr hs

end Algebra

lemma gap {m d : ℕ} (hm : Odd m) (hd : Odd d) (ne : d ≠ m) :
    ∃ s r : ℕ, 0<s ∧ Odd r ∧ (d=m+2^s*r ∨ m=d+2^s*r) := by
  have aux (m d : ℕ) (hm : Odd m) (hd : Odd d) (lt : m < d) :
      ∃ s r : ℕ, 0<s ∧ Odd r ∧ d=m+2^s*r := by
    obtain ⟨s,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show d-m ≠ 0 by omega) 2 (by decide)
    have hs : 0 < s := by
      rw [Nat.odd_iff] at hm hd
      by_contra! h
      rw [show s=0 by omega, pow_zero, one_mul] at he
      omega
    exact ⟨s,r,hs,Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hr), by omega⟩
  rcases ne.lt_or_gt with h|h
  · obtain ⟨s,r,hs,hr,he⟩ := aux d m hd hm h
    exact ⟨s,r,hs,hr,.inr he⟩
  · obtain ⟨s,r,hs,hr,he⟩ := aux m d hm hd h
    exact ⟨s,r,hs,hr,.inl he⟩

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T : R} {m d t : ℕ}

omit [PerfectRing k 2] in
lemma exactOdd (hm : Odd m) (hx : D.rd x ≠ 0) (ht : 0<t)
    (et : D.Ex (x-D.lf (D.rd x)) t) (te : t ≤ D.e) :
    ∃ b : R, x^m-D.lf (D.rd x^m) = (x-D.lf (D.rd x))*b ∧
      D.rd b = (D.rd x)^(m-1) ∧ D.Lo (b-D.lf ((D.rd x)^(m-1))) t := by
  let a := D.lf (D.rd x)
  have ha : IsUnit a := (D.un _).mp (by simpa [a])
  obtain ⟨z,hz⟩ := ha.dvd (a:=x-a)
  have ez : D.Lo z t := ha.dvd_mul_left.mp (by rw [← hz];exact et.lo)
  obtain ⟨w,hw⟩ := Below.first z m
  have hm1 : 0 < m := hm.pos
  refine ⟨a^(m-1)*((m:R)+z*w),?_,?_,?_⟩
  · rw [map_pow]
    change x^m-a^m=(x-a)*_
    rw [hz,show x=a*(1+z) by linear_combination hz,mul_pow,hw]
    conv_rhs => rw [mul_assoc, ← mul_assoc z, mul_comm z (a^(m-1)), mul_assoc, ← mul_assoc a,
      ← pow_succ',Nat.sub_add_cancel hm1]
    ring
  · simp [a,Below.cast_odd k hm,ez.red ht]
  · rw [map_pow]
    have h₂ : (2:R) ∣ (m:R)-1 := by
      obtain ⟨u,rfl⟩ := hm
      exact ⟨u,by push_cast;ring⟩
    have hL : D.Lo ((m:R)-1) t := by
      exact ((show D.Lo ((m:R)-1) D.e from D.at_two.lo.trans h₂).down te)
    convert (hL.add (ez.right w)).left (a^(m-1)) using 1
    unfold a;ring

end MSW.Place.Double
