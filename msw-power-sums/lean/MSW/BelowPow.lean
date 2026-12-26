module

public import MSW.BelowCurv

@[expose] public section

/-! Controlling principal units through repeated squaring. -/
noncomputable section
namespace MSW.Place.Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]

omit [CharP k 2] in
include D in
theorem total (x y : R) : x ∣ y ∨ y ∣ x := by
  by_cases hx : x = 0
  · exact Or.inr (hx ▸ dvd_zero y)
  by_cases hy : y = 0
  · exact Or.inl (hy ▸ dvd_zero x)
  obtain ⟨m, hm⟩ := D.at_some hx
  obtain ⟨n, hn⟩ := D.at_some hy
  rcases le_total m n with h|h
  · exact Or.inl (hm.dvd (hn.lo.down h))
  · exact Or.inr (hn.dvd (hm.lo.down h))

variable {z l : R}

theorem linear (hz : D.rd z = 0) {m : ℕ} (ho : Odd m) :
    ∃ U, D.rd U = 1 ∧ (1+z)^m = 1+z*U := by
  obtain ⟨r,hr⟩ := first z m
  exact ⟨m+z*r, by simp [hz,cast_odd k ho], by rw [hr]; ring⟩

omit [CharP k 2] in
theorem succPow {s : ℕ} (hs : 0 < s) : 2 ≤ 2^s :=
  Nat.le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) hs)

theorem frob (hz : D.rd z = 0) (s : ℕ) :
    ∃ W : R, (2 ≤ s → D.rd W = 0) ∧ (1+z)^(2^s) = 1+z^(2^s)+2*z*W := by
  induction s with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨W,hW,e⟩ := ih
    let q := 2^s
    refine ⟨z^(q-1)+2*W*(1+z^q+z*W), ?_, ?_⟩
    · intro hs
      have hq : 2 ≤ q := succPow (s:=s) (by omega)
      have two : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
      simp [hz, map_ofNat, two, zero_pow (show q-1 ≠ 0 by omega)]
    · rw [pow_succ, pow_mul, pow_mul, e]
      have zq : z*z^(q-1) = z^q := by
        rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ q from Nat.pow_pos (by decide))]
      change (1+z^q+2*z*W)^2 = _
      linear_combination -2*zq

theorem shallow {s m : ℕ} (hs : 0 < s) (ho : Odd m)
    (hz : D.rd z = 0) (dv : z^(2^s) ∣ (2:R)) (t : R) :
    ∃ E : R, (2 ≤ s → D.rd E = 0) ∧
      (1+z*t)^(2^s*m) = 1 + z^(2^s)*(t^(2^s)+z*E) := by
  let q := 2^s
  have hq : 2 ≤ q := succPow hs
  obtain ⟨f, hf⟩ := dv
  obtain ⟨W,hw,ew⟩ := frob D (show D.rd (z*t) = 0 by simp [hz]) s
  let B := t^q+z*(f*t*W)
  have e : (1+z*t)^q = 1+z^q*B := by
    rw [ew, mul_pow, hf]
    unfold B q
    ring
  obtain ⟨r,hr⟩ := first (z^q*B) m
  obtain ⟨d,hd⟩ := ho
  have em : (m:R) = 1+z^q*(f*d) := by
    rw [hd,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat, hf]
    unfold q
    ring
  refine ⟨f*t*W + z^(q-1)*(f*d*B+B^2*r), ?_, ?_⟩
  · intro hs'
    simp [hw hs',hz,zero_pow (show q-1 ≠ 0 by omega)]
  · rw [pow_mul, e, hr, em]
    have zq : z*z^(q-1) = z^q := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    change 1 + (1+z^q*(f*d))*(z^q*B)+(z^q*B)^2*r =
      1+z^q*(t^q+z*(f*t*W+z^(q-1)*(f*d*B+B^2*r)))
    calc
      _ = 1+z^q*(B+z^q*(f*d*B+B^2*r)) := by ring
      _ = _ := by
        linear_combination -z^q*(f*d*B+B^2*r)*zq

theorem deep {s m : ℕ} (hz : D.rd z = 0) (dv : ¬z^(2^s) ∣ (2:R)) (t : R) :
    ∃ u : R, D.rd u = 0 ∧ (1+z*t)^(2^s*m) = 1 + 2*u := by
  obtain ⟨w,hw⟩ := (total D (z^(2^s)) 2).resolve_left dv
  have rw' : D.rd w = 0 := by
    by_contra h
    exact dv (((D.un _).mp h).dvd_mul_right.mp (hw ▸ dvd_refl (z^(2^s))))
  obtain ⟨W,_,ew⟩ := frob D (show D.rd (z*t) = 0 by simp [hz]) s
  let B := w*t^(2^s)+z*t*W
  have e : (1+z*t)^(2^s) = 1+2*B := by
    rw [ew, mul_pow, hw]
    unfold B
    ring
  obtain ⟨r,hr⟩ := first (2*B) m
  refine ⟨m*B+2*B^2*r, ?_, ?_⟩
  · simp [B,rw',hz]
  · rw [pow_mul,e,hr]; ring

end MSW.Place.Below
