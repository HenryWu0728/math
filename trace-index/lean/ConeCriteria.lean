import Socle
namespace TraceIndex
namespace Cone
variable {S : TraceIndex.Semigroup} {K : Type} [Field K] {s : Shape}
  {q a d b : ℕ} {m n k : Mon}


theorem artin_is_reduction (M : Model S s) (H : ByRow q a d b s) (h : Steps S s) (p : Poly K) :
    p∈artin s K ↔ ∃ w : FiberCone S K, w*fiberX S K = fiberMap (K:=K) h p := by
  rw [artin,sup_comm,Ideal.mem_span_singleton_sup,← fiber_kernel M H h]
  let φ := fiberMap (K:=K) h
  have ex : φ (varX K)=fiberX S K := X_of_poly h
  constructor
  · rintro ⟨a,b,hb,rfl⟩
    refine ⟨φ a,?_⟩
    change φ a * _ = φ _
    have ez : φ b=0 := hb
    rw [map_add,map_mul,ex,ez,add_zero]
  rintro ⟨w,hw⟩
  obtain ⟨g,rfl⟩ := fiber_surjective M h w
  refine ⟨g,p-g*varX K,?_,by rw [add_comm,sub_add_cancel]⟩
  change φ (p-g*varX K)=0
  rw [map_sub,map_mul,ex,sub_eq_zero]
  exact hw.symm

theorem fixed_if_extra (H : ByRow q a d b s) (ht : s.t=0) (ne : s.kind≠Kind.binary) :
    s.kind=Kind.fixed := by
  cases H <;> simp [fixed,moving,binary] at ht ne ⊢

theorem socle_single (K : Type) [Field K] (M : Model S s) (H : ByRow q a d b s)
    (ht : s.t=0) :
    (∀ p : Poly K, InSocle s p → ∃ c : K, p-term (0,s.r,0) c ∈ artin s K) ↔
      s.kind=Kind.binary := by
  have form : ∀ c : K, socleForm s c 0 = term (0,s.r,0) c := by
    intro c
    unfold socleForm term
    rw [AddMonoidAlgebra.single_zero,add_zero]
  constructor
  · intro single
    by_contra ne
    have hf := fixed_if_extra H ht ne
    have hv : InSocle s (varZ K) := by
      rw [socle_iff M H ht]
      intro i _
      simp [varZ,term,AddMonoidAlgebra.single_apply]
    obtain ⟨c,hc⟩ := single _ hv
    rw [← form c] at hc
    have h := ((socle_basis M H ht _ _ _).mp hc).2.2 hf
    simp [varZ,term,AddMonoidAlgebra.single_apply] at h
  intro bin p hp
  refine ⟨p (0,s.r,0),?_⟩
  rw [← form,socle_basis M H ht]
  exact ⟨hp,rfl,fun hf => False.elim (by rw [bin] at hf; contradiction)⟩

theorem binary_type (H : ByRow q a d b s) (hq : 2≤q) (f : Family S q a d b) :
    s.kind=Kind.binary ↔ Count (B S) 2 := by
  have v := sufficiency hq f
  have choice : Count (B S) 2 ∨ Count (B S) 3 := by
    cases table_mode hq f.positive v.layout v.table with
    | binary ht => exact .inl (count_two f.positive ht)
    | fixed ht dz _ _ _ | moving ht dz _ _ _ => exact .inr (count_three f.positive dz ht)
  have iff : Count (B S) 2 ↔ ¬ Row3 q a d b := by
    constructor
    · intro h r
      have := count_unique h ((type_three_iff hq f).mpr r)
      omega
    intro h
    exact choice.resolve_right (fun c => h ((type_three_iff hq f).mp c))
  rw [iff]
  cases H with
  | A _ hh hs eb he ea => exact ⟨fun _ r => r.not_A hq f.coprime hh hs eb he ea,fun _ => rfl⟩
  | D hp hl eb ea => exact ⟨fun _ r => r.not_D hq f.coprime hp hl eb ea,fun _ => rfl⟩
  | @B n h c hn hh eb he ea _ =>
    exact ⟨by simp [fixed],fun k => False.elim (k (.inl ⟨n,h,hn,hh,eb,he,ea⟩))⟩
  | @C p hp eb ea =>
    exact ⟨by simp [moving],fun k => False.elim (k (.inr ⟨p,hp,eb,ea⟩))⟩

/-- Regularity and the exact socle criterion in the one-dimensional
graded setting. The socle in the regular case has a basis consisting
of the last pure power, together with Z precisely for row B. -/
theorem corollary_6_2_criterion (K : Type) [Field K] (hq : 2≤q) (f : Family S q a d b) :
    ∃ s, ByRow q a d b s ∧ Model S s ∧
    ((Function.Injective (fun p : FiberCone S K => fiberX S K*p) ∧
       ∀ p : Poly K, InSocle s p → ∃ c : K, p-term (0,s.r,0) c ∈ artin s K)
       ↔ Count (B S) 2) := by
  obtain ⟨s,H,M,T⟩ := models hq f
  refine ⟨s,H,M,?_⟩
  rw [X_criterion K T,← binary_type H hq f]
  constructor
  · exact fun h => (socle_single K M H h.1).mp h.2
  intro bin
  have ht : s.t=0 := by cases H <;> simp [fixed,moving,binary] at bin ⊢
  exact ⟨ht,(socle_single K M H ht).mpr bin⟩

end Cone
end TraceIndex
