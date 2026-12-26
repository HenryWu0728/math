module

public import MSW.Below

@[expose] public section

/-! Binary expansions through the middle term, with integral error bounds. -/
noncomputable section
namespace MSW.Place.Cyclo
open Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]

omit [IsDomain R] in
theorem two_terms (a b : R) {s : ℕ} (hs : 0 < s) :
    ∃ w : R, (a+b)^(2^s) = a^(2^s)+b^(2^s)+2*(a*b)^(2^(s-1))+2*2*w := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : s = 0
    · subst s
      exact ⟨0, by norm_num; ring⟩
    obtain ⟨w,ew⟩ := ih (by omega)
    let W := (a*b)^(2^(s-1))+2*w
    refine ⟨W*(a^(2^s)+b^(2^s)+W), ?_⟩
    rw [Nat.succ_sub_one, pow_succ 2 s, pow_mul, pow_mul, pow_mul, ew, mul_pow a b]
    unfold W
    ring

omit [IsDomain R] in
theorem middle (a b : R) (s : ℕ) :
    ∃ w : R, (a+b)^(2^s) = a^(2^s)+b^(2^s)+2*w := by
  cases s with
  | zero => exact ⟨0, by simp⟩
  | succ s =>
    obtain ⟨w,e⟩ := two_terms a b (Nat.succ_pos s)
    exact ⟨(a*b)^(2^s)+2*w, by rw [e,Nat.succ_sub_one]; simp only [Nat.succ_eq_add_one]; ring⟩

omit [IsDomain R] in
theorem mulPowErr (u : R) (m : ℕ) :
    ∃ w : R, (1+2*u)^m = 1+2*u*(m+2*w) := by
  obtain ⟨w,e⟩ := first (2*u) m
  exact ⟨u*w, by rw [e]; ring⟩

include D in
theorem normalize (u : R) (n : ℕ) :
    ∃ w : R, (1+2*u)^n = 1+2*n*(u+u^2*((n:R)-1+2*w)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; exact ⟨0, by simp⟩
    by_cases ho : Odd n
    · obtain ⟨r,hr⟩ := first (2*u) n
      have nu : IsUnit (n : R) := (D.un _).mp (by rw [map_natCast, cast_odd k ho]; exact one_ne_zero)
      obtain ⟨w,hw⟩ := nu.dvd (a := r)
      obtain ⟨m,hm⟩ := ho
      refine ⟨w-m, ?_⟩
      rw [hr,hw,hm,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      ring
    obtain ⟨m,hm⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
    obtain ⟨w,ew⟩ := ih m (by omega)
    let r : R := (m:R)-1+2*w
    have sq : ∃ z : R, (1+u*r)^2 = 1 + u^2*r^2 + 2*z := ⟨u*r,by ring⟩
    obtain ⟨z,hz⟩ := sq
    obtain ⟨b,hb⟩ : ∃ b : R, (m:R)*r=2*b := by
      by_cases om : Odd m
      · obtain ⟨b,hb⟩ := om
        refine ⟨m*(b+w), ?_⟩
        unfold r
        rw [hb,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
        ring
      · obtain ⟨b,hb⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp om)
        exact ⟨b*r,by rw [hb,Nat.cast_mul,Nat.cast_ofNat];ring⟩
    refine ⟨w + m*z + u^2*b*r, ?_⟩
    rw [hm,mul_comm 2 m,pow_mul,ew,Nat.cast_mul,Nat.cast_ofNat]
    change (1+2*(m:R)*(u+u^2*r))^2 = _
    calc
      _ = 1+4*(m:R)*(u+u^2*(r+m*(1+u*r)^2)) := by ring
      _ = _ := by
        rw [hz]
        unfold r at *
        linear_combination 4*(m:R)*u^4*((m:R)-1+2*w)*hb

end MSW.Place.Cyclo
