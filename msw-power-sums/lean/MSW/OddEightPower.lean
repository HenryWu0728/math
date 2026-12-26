module

public import MSW.OddHighPowers

@[expose] public section

/-! Two-term expansion retaining the factor supplied by the exponent. -/
noncomputable section
namespace MSW.Place.Eight
variable {R k : Type*} [CommRing R]

theorem even_prod (d : ℕ) : ∃ b : ℕ, 2*(b:R)=d*((d:R)-1) := by
  rcases Nat.even_or_odd d with ⟨m,rfl⟩|⟨m,rfl⟩
  · cases m with
    | zero => exact ⟨0,by simp⟩
    | succ m => exact ⟨(m+1)*(2*m+1),by push_cast; ring⟩
  · exact ⟨m*(2*m+1),by push_cast; ring⟩

private theorem pow64 (h : R) (d : ℕ) :
    ∃ t, (1+4*h)^d=1+4*d*h+8*d*((d:R)-1)*h^2+64*t := by
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨t,e⟩ := ih
    obtain ⟨b,f⟩ := even_prod d (R:=R)
    refine ⟨t*(1+4*h)+b*h^3,?_⟩
    rw [pow_succ,e,Nat.cast_succ]
    linear_combination -32*h^3*f

variable [IsDomain R] [Field k] (D : Place R k) [CharP k 2]

include D in
private theorem normalized64 (h : R) (d : ℕ) :
    ∃ t, (1+4*h)^d=1+4*d*(h+2*((d:R)-1)*h^2+16*t) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases z : d=0
    · subst d; exact ⟨0,by simp⟩
    rcases Nat.even_or_odd d with ⟨s,rfl⟩|o
    · obtain ⟨t,e⟩ := ih s (by omega)
      obtain ⟨b,f⟩ := even_prod s (R:=R)
      let v := ((s:R)-1)*h^2+8*t
      refine ⟨t+(b*h^2+4*s*t)*(h+v),?_⟩
      have g : (s:R)*v=2*(b*h^2+4*s*t) := by unfold v; linear_combination -h^2*f
      rw [pow_add,e,Nat.cast_add]
      unfold v at *
      linear_combination 64*s*(h+(((s:R)-1)*h^2+8*t))*g
    obtain ⟨t,e⟩ := pow64 h d
    have un : IsUnit (d:R) := (D.un _).mp (by rw [map_natCast,odd_cast_one o]; exact one_ne_zero)
    obtain ⟨v,rfl⟩ := (show (d:R) ∣ t from un.dvd)
    exact ⟨v,by rw [e]; ring⟩

include D in
theorem odd_expand {w : R} (h : (4:R) ∣ w-1) (r : ℕ) :
    ∃ u, 2*(w^r-1)=r*(2*(w-1)+((r:R)-1)*(w-1)^2+128*u) := by
  obtain ⟨v,e⟩ := h
  obtain ⟨u,f⟩ := normalized64 D v r
  refine ⟨u,?_⟩
  rw [e,show w=1+4*v by linear_combination e,f]
  ring

omit [IsDomain R] in
theorem even_expand {w : R} (h : (4:R) ∣ w-1) {d b : ℕ} (f : 2*(b:R)=d*((d:R)-1)) :
    ∃ u, w^d=1+d*(w-1)+b*(w-1)^2+32*u := by
  obtain ⟨v,e⟩ := h
  obtain ⟨u,g⟩ := pow64 v d
  refine ⟨2*u,?_⟩
  rw [e,show w=1+4*v by linear_combination e,g]
  linear_combination -8*v^2*f

end MSW.Place.Eight
