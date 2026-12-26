module

public import MSW.BelowDirection

@[expose] public section

/-! The shallow branch cannot persist across a second odd degree with the same residues. -/
noncomputable section
namespace MSW.Place.Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y z l P V : R} {a n s m : ℕ}

omit [CharP k 2] [PerfectRing k 2] in
include D in
theorem double_zero (hs : 0 < s) (dv : z^(2^s) ∣ (2:R))
    (hp : P^(2^s) = P) (hv : V^(2^s) = V) (dl : z ∣ P+V*l) :
    z^2 ∣ P+V*l^(2^s) := by
  have eq : D.tr D.e ((P+V*l)^(2^s)) = D.tr D.e (P+V*l^(2^s)) := by
    rw [map_pow, map_add, add_pow_expChar_pow, map_mul, mul_pow,
      ← map_pow, ← map_pow (D.tr D.e) V, hp, hv, map_add, map_mul, map_pow]
  have dl' : z^(2^s) ∣ (P+V*l)^(2^s) := pow_dvd_pow_of_dvd dl _
  have dv' := dv.trans (D.at_two.dvd (D.same.mp eq))
  exact (pow_dvd_pow z (succPow hs)).trans ((dvd_sub_right dl').mp dv')

omit [PerfectRing k 2] in
theorem impossible {U W E F : R}
    (hs : 0 < s) (hz : D.rd z = 0) (dv : z^(2^s) ∣ (2:R))
    (p : D.rd P ≠ 0) (v : D.rd V ≠ 0)
    (tp : D.lf (D.rd P) = P) (tv : D.lf (D.rd V) = V)
    (sm : 1+D.rd P+D.rd V = 0) (dl : z ∣ P+V*l)
    (hu : D.rd U = 1) (hw : D.rd W = 1)
    (he : 2 ≤ s → D.rd E = 0) (hf : 2 ≤ s → D.rd F = 0)
    (eq : P*(1+z*U)*(1+z*E)+V*(1+z*l*W)*(l^(2^s)+z*F) = 0) : False := by
  let q := 2^s
  have nz : z ≠ 0 := by
    intro he
    rw [he,zero_pow (pow_ne_zero s (by decide : (2:ℕ) ≠ 0)), zero_dvd_iff] at dv
    exact D.at_two.ne dv
  have red (M : R) (h : z ∣ M) : D.rd M = 0 :=
    (D.ker _).mpr (((D.ker _).mp hz).trans h)
  have d₁ : D.rd P+D.rd V*D.rd l = 0 := by simpa using red _ dl
  have d₂ : D.rd P+D.rd V*(D.rd l)^q = 0 := by simpa [hz] using congrArg D.rd eq
  obtain ⟨fp,fv⟩ := fixed sm d₁ d₂
  have h₂ : 2 ≤ s := by
    by_contra hh
    have sq : D.rd P ^ 2 = D.rd P := by simpa [show s = 1 by omega] using fp
    have e : D.rd P = 1 := by
      apply mul_left_cancel₀ p
      rw [← pow_two, sq, mul_one]
    apply v
    rw [e, CharTwo.add_self_eq_zero, zero_add] at sm
    exact sm
  have hp : P^q = P := calc
    P^q = D.lf (D.rd P ^ q) := by rw [map_pow,tp]
    _ = P := by rw [fp,tp]
  have hv : V^q = V := calc
    V^q = D.lf (D.rd V ^ q) := by rw [map_pow,tv]
    _ = V := by rw [fv,tv]
  have base := double_zero D hs dv hp hv dl
  let M := P*(E+U*(1+z*E))+V*(F+l*W*(l^q+z*F))
  have dm : z ∣ M := by
    apply (mul_dvd_mul_iff_left nz).mp
    rw [← sq, show z*M = -(P+V*l^q) by unfold M q; linear_combination eq]
    exact dvd_neg.mpr base
  have d₃ : D.rd P + D.rd V*(D.rd l*D.rd l^q) = 0 := by
    simpa [M, hz, hu, hw, he h₂, hf h₂] using red _ dm
  have hl : D.rd l = 1 := by
    apply mul_left_cancel₀ p
    linear_combination D.rd l*d₂ - d₃
  rw [hl, mul_one] at d₁
  apply one_ne_zero (α:=k)
  linear_combination sm-d₁

theorem bound (ha : Odd a) (hs : 0 < s) (hm : Odd m)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (hz : D.rd z = 0)
    (ex : x = D.lf (D.rd x)*(1+z)) (ey : y = D.lf (D.rd y)*(1+z*l))
    (rx : D.rd x^(2^s*m) = 1) (ry : D.rd y^(2^s*m) = 1)
    (ea : 1+x^a+y^a = 0) (en : 1+x^(a+2^s*m)+y^(a+2^s*m) = 0) :
    ¬ z^(2^s) ∣ (2:R) := by
  intro dv
  have nz : z ≠ 0 := by
    intro he
    rw [he,zero_pow (pow_ne_zero s (by decide : (2:ℕ) ≠ 0)), zero_dvd_iff] at dv
    exact D.at_two.ne dv
  obtain ⟨U,hu,eu⟩ := linear D hz ha
  obtain ⟨W,hw,ew⟩ := linear D (show D.rd (z*l) = 0 by simp [hz]) ha
  obtain ⟨E,he,ee⟩ := shallow D hs hm hz dv 1
  obtain ⟨F,hf,ef⟩ := shallow D hs hm hz dv l
  rw [mul_one,one_pow] at ee
  let P := D.lf (D.rd x^a)
  let V := D.lf (D.rd y^a)
  have px : x^a = P*(1+z*U) := by rw [ex,mul_pow,eu]; simp [P]
  have vy : y^a = V*(1+z*l*W) := by rw [ey,mul_pow,ew]; simp [V]
  have nx : x^(2^s*m) = 1+z^(2^s)*(1+z*E) := by
    rw [ex,mul_pow,← map_pow,rx,map_one,one_mul,ee]
  have ny : y^(2^s*m) = 1+z^(2^s)*(l^(2^s)+z*F) := by
    rw [ey,mul_pow,← map_pow,ry,map_one,one_mul,ef]
  have dl := (direction D ha hz ex ey ea).2 ((pow_dvd_pow z (succPow hs)).trans dv)
  apply impossible D hs hz dv (P:=P) (V:=V) (by simpa [P] using pow_ne_zero a hx)
    (by simpa [V] using pow_ne_zero a hy) (by simp [P]) (by simp [V])
    (by simpa [P,V] using reduce D ea) dl hu hw he hf
  apply mul_left_cancel₀ (pow_ne_zero (2^s) nz)
  rw [pow_add,pow_add,nx,ny,px,vy] at en
  rw [px,vy] at ea
  linear_combination en-ea

end MSW.Place.Below
