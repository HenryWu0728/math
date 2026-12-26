module

public import MSW.BelowPow

@[expose] public section

/-! The direction of a pair of principal units of finite order. -/
noncomputable section
namespace MSW.Place.Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] {z l : R}

theorem kill_odd {x : R} (hx : D.rd x = 1) {m : ℕ} (ho : Odd m) (e : x^m = 1) :
    x = 1 := by
  have hz : D.rd (x-1) = 0 := by simp [hx]
  obtain ⟨U,hu,eu⟩ := linear D hz ho
  rw [add_sub_cancel, e] at eu
  have hn := ((D.un _).mp (hu ▸ one_ne_zero : D.rd U ≠ 0)).ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -eu : (x-1)*U = 0)).resolve_right hn)

theorem signs {s : ℕ} (hz : D.rd z = 0) (e : (1+z)^(2^(s+1)) = 1) :
    ∃ r : R, z^(2^s) = 2*r ∧ (D.rd r = 0 ∨ D.rd r = -1) ∧
      (D.rd r = 0 → (1+z)^(2^s) = 1) := by
  rw [pow_succ 2 s, pow_mul] at e
  obtain ⟨W,_,ew⟩ := frob D hz s
  rcases sq_eq_one_iff.mp e with h|h
  · refine ⟨-(z*W), ?_, Or.inl (by simp [hz]), fun _ => h⟩
    linear_combination h-ew
  · refine ⟨-1-z*W, ?_, Or.inr (by simp [hz]), ?_⟩
    · linear_combination h-ew
    · simp [hz]

variable [PerfectRing k 2]

theorem kill_pow (hz : D.rd z = 0) (h₀ : D.rd l ≠ 0) (h₁ : D.rd l ≠ 1)
    (s : ℕ) (ex : (1+z)^(2^s) = 1) (ey : (1+z*l)^(2^s) = 1) : z = 0 := by
  induction s with
  | zero => simpa using ex
  | succ s ih =>
    obtain ⟨r,hr,ar,cr⟩ := signs D hz ex
    obtain ⟨t,ht,at',ct⟩ := signs D (by simp [hz] : D.rd (z*l) = 0) ey
    rw [mul_pow,hr,mul_assoc] at ht
    have et := congrArg D.rd (mul_left_cancel₀ D.at_two.ne ht)
    rw [map_mul, map_pow] at et
    rcases ar with ar|ar
    · exact ih (cr ar) (ct (by rw [← et, ar, zero_mul]))
    · exfalso
      have el : D.rd l ^ (2^s) ≠ 0 := pow_ne_zero _ h₀
      rcases at' with at'|at'
      · exact mul_ne_zero (ar ▸ neg_ne_zero.mpr one_ne_zero : D.rd r ≠ 0) el (et.trans at')
      · rw [ar, at'] at et
        apply h₁
        apply (iterateFrobeniusEquiv k 2 s).injective
        change D.rd l ^ (2^s) = (1:k)^(2^s)
        rw [one_pow]
        linear_combination -et

theorem kill (hz : D.rd z = 0) (h₀ : D.rd l ≠ 0) (h₁ : D.rd l ≠ 1)
    {n : ℕ} (hn : 0 < n) (ex : (1+z)^n = 1) (ey : (1+z*l)^n = 1) : z = 0 := by
  obtain ⟨s,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  have ho : Odd m := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hm)
  rw [pow_mul] at ex ey
  exact kill_pow D hz h₀ h₁ s (kill_odd D (by simp [hz]) ho ex) (kill_odd D (by simp [hz]) ho ey)

end MSW.Place.Below
