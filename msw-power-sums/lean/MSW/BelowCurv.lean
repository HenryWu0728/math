module

public import MSW.Residue

@[expose] public section

/-! A second-order estimate for comparing power sums at two even gaps. -/
noncomputable section
namespace MSW.Place.Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]

omit [IsDomain R] in
theorem first (z : R) (b : ℕ) : ∃ r : R, (1+z)^b = 1 + b*z + z^2*r := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨b+(1+z)*r, by rw [pow_succ, hr, Nat.cast_succ]; ring⟩

theorem cast_odd (k : Type*) [Field k] [CharP k 2] {n : ℕ} (ho : Odd n) :
    (n : k) = 1 := by
  obtain ⟨m, rfl⟩ := ho
  rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k 2, zero_mul, zero_add, Nat.cast_one]

variable {u v : R}

theorem normalize (hu : D.rd u = 0) (n : ℕ) :
    ∃ W : R, D.rd W = (n : k)-1 ∧ (1+2*u)^n = 1+2*u*n*(1+u*W) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨-1, by simp, by simp⟩
    by_cases ho : Odd n
    · obtain ⟨r, hr⟩ := first (2*u) n
      have nu : IsUnit (n : R) := (D.un _).mp (by rw [map_natCast, cast_odd k ho]; exact one_ne_zero)
      obtain ⟨w, hw⟩ := nu.dvd (a := 2*r)
      refine ⟨w, ?_, ?_⟩
      · have e := congrArg D.rd hw
        rw [map_mul, map_mul, map_natCast, cast_odd k ho, map_ofNat, show (2 : k) = 0 from
          by simpa using CharP.cast_eq_zero k 2, zero_mul, one_mul] at e
        rw [cast_odd k ho, sub_self, e]
      · rw [hr]
        linear_combination 2*u^2*hw
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
    obtain ⟨W, hW, eq⟩ := ih m (by omega)
    refine ⟨W + m*(1+u*W)^2, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, map_natCast, map_one, hW, hu, hm, Nat.cast_mul,
        Nat.cast_ofNat]
      ring
    · rw [hm, mul_comm 2 m, pow_mul, eq, Nat.cast_mul, Nat.cast_ofNat]
      ring

theorem shifted (hu : D.rd u = 0) (j n : ℕ) :
    ∃ W : R, D.rd W = (n : k)-1 ∧
      (1+2*u)^(j+n)-(1+2*u)^j = 2*u*n*(1+u*W) := by
  obtain ⟨W, hW, eq⟩ := normalize D hu n
  obtain ⟨r, hr⟩ := first (2*u) j
  refine ⟨W + 2*(j+2*u*r)*(1+u*W), ?_, ?_⟩
  · have two : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
    simp [map_ofNat,two, hW]
  · rw [pow_add, hr, eq]
    ring

variable [CharZero R] {P V : R}

theorem relation (hu : D.rd u = 0) (hv : D.rd v = 0)
    {j n : ℕ} (hn : 0 < n)
    (e₀ : 1 + P*(1+2*u)^j + V*(1+2*v)^j = 0)
    (e₁ : 1 + P*(1+2*u)^(j+n) + V*(1+2*v)^(j+n) = 0) :
    ∃ A B : R, D.rd A = (n:k)-1 ∧ D.rd B = (n:k)-1 ∧
      P*u*(1+u*A)+V*v*(1+v*B) = 0 := by
  obtain ⟨A, a, ea⟩ := shifted D hu j n
  obtain ⟨B, b, eb⟩ := shifted D hv j n
  refine ⟨A, B, a, b, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne (Nat.cast_ne_zero (R := R).mpr hn.ne'))
  linear_combination e₁ - e₀ - P*ea - V*eb

omit [CharP k 2] [CharZero R] in
theorem distinct_slopes (hu : D.rd u = 0) (hv : D.rd v = 0)
    (p : D.rd P ≠ 0) (q : D.rd V ≠ 0) (sum : 1+P+V = 0)
    {A B C F : R} (a : D.rd A = 0) (b : D.rd B = 0) (c : D.rd C = -1) (f : D.rd F = -1)
    (e₀ : P*u*(1+u*A)+V*v*(1+v*B) = 0)
    (e₁ : P*u*(1+u*C)+V*v*(1+v*F) = 0) :
    u = 0 ∧ v = 0 := by
  have un : IsUnit (V*(1+v*B)) := (D.un _).mp (by simp [hv,q])
  have dv : u ∣ v := by
    apply un.dvd_mul_left.mp
    exact ⟨-(P*(1+u*A)), by linear_combination e₀⟩
  obtain ⟨l, rfl⟩ := dv
  by_cases uz : u = 0
  · simp [uz]
  have z₁ : P*(1+u*A)+V*l*(1+u*l*B) = 0 := by
    apply mul_left_cancel₀ uz
    linear_combination e₀
  have z₂ : P*(C-A)+V*l^2*(F-B) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 uz)
    linear_combination e₁ - e₀
  have r₁ := congrArg D.rd z₁
  have r₂ := congrArg D.rd z₂
  have r₀ := congrArg D.rd sum
  simp [hu] at r₁
  simp [a,b,c,f] at r₂
  simp only [map_add,map_one,map_zero] at r₀
  exfalso
  apply mul_ne_zero p (show (1:k) ≠ 0 from one_ne_zero)
  linear_combination D.rd P*r₀ - (D.rd P-D.rd V*D.rd l)*r₁ + D.rd V*r₂

theorem curvature (hu : D.rd u = 0) (hv : D.rd v = 0)
    (p : D.rd P ≠ 0) (q : D.rd V ≠ 0) (sum : 1+P+V = 0)
    {h i : ℕ} (hp : 0 < h) (hi : h < i) (ho : Odd h ∨ Odd i)
    (e₀ : 1 + P*(1+2*u)^h + V*(1+2*v)^h = 0)
    (e₁ : 1 + P*(1+2*u)^i + V*(1+2*v)^i = 0) :
    u = 0 ∧ v = 0 := by
  let T (n : ℕ) := 1 + P*(1+2*u)^n + V*(1+2*v)^n = 0
  have tz : T 0 := by simpa [T]
  obtain ⟨n, hn, on', tn⟩ : ∃ n, 0 < n ∧ Odd n ∧ T (0+n) := by
    rcases ho with o | o
    · exact ⟨h, hp, o, by rw [zero_add]; exact e₀⟩
    · exact ⟨i, hp.trans hi, o, by rw [zero_add]; exact e₁⟩
  obtain ⟨j, m, hm, em, tj, tm⟩ : ∃ j m, 0 < m ∧ 2 ∣ m ∧ T j ∧ T (j+m) := by
    by_cases oh : Odd h
    · by_cases oi : Odd i
      · rw [Nat.odd_iff] at oh oi
        exact ⟨h, i-h, by omega, by omega, e₀, by rw [Nat.add_sub_of_le hi.le]; exact e₁⟩
      · exact ⟨0, i, hp.trans hi, even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp oi), tz,
          by rw [zero_add]; exact e₁⟩
    · exact ⟨0, h, hp, even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp oh), tz,
        by rw [zero_add]; exact e₀⟩
  obtain ⟨A,B,a,b,r⟩ := relation D hu hv hn tz tn
  obtain ⟨C,F,c,f,s⟩ := relation D hu hv hm tj tm
  rw [cast_odd k on', sub_self] at a b
  rw [(CharP.cast_eq_zero_iff k 2 _).mpr em, zero_sub] at c f
  exact distinct_slopes D hu hv p q sum a b c f r s

end MSW.Place.Below
