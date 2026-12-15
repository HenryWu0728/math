import FiberRing
namespace TraceIndex
namespace Cone
variable {S : TraceIndex.Semigroup} {K : Type} [Field K] {s : Shape}
  {q a d b : ℕ} {m n k : Mon}


def Flat (s : Shape) (m : Mon) := m.1=0 ∧ normal s m

noncomputable def varX (K : Type) [Field K] : Poly K := term (1,0,0) 1
noncomputable def varY (K : Type) [Field K] : Poly K := term (0,1,0) 1
noncomputable def varZ (K : Type) [Field K] : Poly K := term (0,0,1) 1

def artin (s : Shape) (K : Type) [Field K] : Ideal (Poly K) :=
  definingIdeal s K ⊔ Ideal.span {varX K}

def noFlat (s : Shape) (K : Type) [Field K] : Ideal (Poly K) where
  carrier := {p | ∀ g : Poly K, ∀ m, Flat s m → (g*p) m=0}
  zero_mem' := by intro g m _; simp
  add_mem' := by
    intro f g hf hg p m hm
    rw [mul_add,Finsupp.add_apply,hf _ _ hm,hg _ _ hm,zero_add]
  smul_mem' := by
    intro a f hf p m hm
    change (p*(a*f)) m=0
    rw [← mul_assoc]
    exact hf _ _ hm

theorem no_multiple (no : ∀ k, ¬Flat s (plus k m)) (c : K) : term m c ∈ noFlat s K := by
  intro p
  induction p using poly_induction with
  | h0 => intro t _; simp
  | ha f g hf hg =>
    intro t ht
    rw [add_mul,Finsupp.add_apply,hf _ ht,hg _ ht,zero_add]
  | hs k b =>
    intro t ht
    rw [term_mul]
    exact Finsupp.single_eq_of_ne (show plus k m≠t from fun e => no k (e.symm ▸ ht))

theorem artin_vanish (H : ByRow q a d b s) (hr : 0<s.r) : artin s K ≤ noFlat s K := by
  refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    rcases hp with ⟨m,hb,rfl⟩|⟨_,rfl⟩
    · exact no_multiple (fun k h => banned (moving_bound H) hb k (.inl h.2)) _
    apply (noFlat s K).sub_mem
    · apply no_multiple
      rintro ⟨x,y,z⟩
      have h := moving_bound H
      simp only [Flat,normal,Normal,plus,topY]
      cases eq : s.kind <;> simp_all <;> omega
    apply no_multiple
    rintro ⟨x,y,z⟩ h
    have hx : x+s.r=0 := h.1
    omega
  intro p hp
  have eq : p=varX K := hp
  rw [eq]
  apply no_multiple
  rintro ⟨x,y,z⟩ h
  have hx : x+1=0 := h.1
  omega

theorem positive_X (hx : 0<m.1) (c : K) : term m c ∈ artin s K := by
  obtain ⟨x,y,z⟩ := m
  change 0<x at hx
  have h : varX K∈artin s K :=
    (show Ideal.span {varX K} ≤ artin s K from le_sup_right) (Ideal.subset_span (by simp))
  have a := Ideal.mul_mem_left _ (term (x-1,y,z) c) h
  rwa [varX,term_mul,mul_one,show plus (x-1,y,z) (1,0,0)=(x,y,z) by simp [plus]; omega] at a

theorem nonflat_mem (M : Model S s) (hr : 0<s.r) (hm : ¬Flat s m) (c : K) :
    term m c∈artin s K := by
  have inc : definingIdeal s K ≤ artin s K := le_sup_left
  by_cases hp : 0<m.1
  · exact positive_X hp _
  by_cases live : kept s m
  · obtain ⟨n,hn,_,eq⟩ := normalize_one M live
    rcases eq with rfl|⟨ht,k,rfl,rfl⟩
    · exact False.elim (hm ⟨by omega,hn⟩)
    have hz := positive_X (s:=s) (m:=plus k (topZ s)) (by change 0<k.1+s.r; omega) c
    simpa only [sub_add_cancel] using (artin s K).add_mem (inc (tie_mem ht k c)) hz
  exact inc (killed_mem M live _)

theorem artin_iff (M : Model S s) (H : ByRow q a d b s) (hr : 0<s.r) (p : Poly K) :
    p∈artin s K ↔ ∀ m, Flat s m → p m=0 := by
  constructor
  · intro h m hm
    simpa only [one_mul] using artin_vanish H hr h 1 m hm
  refine Finsupp.induction (p:=fun f : Mon →₀ K =>
    (∀ m, Flat s m → f m=0) → (f : Poly K)∈artin s K) p (fun _ => (artin s K).zero_mem) ?_
  intro m c f off ne ih h
  have hn : ¬Flat s m := by
    intro h0
    have eq := h m h0
    have hz : f m=0 := Finsupp.not_mem_support_iff.mp off
    rw [Finsupp.add_apply,Finsupp.single_eq_same,hz,add_zero] at eq
    exact ne eq
  refine (artin s K).add_mem (nonflat_mem M hr hn c) (ih ?_)
  intro k hk
  have he := h k hk
  rwa [Finsupp.add_apply,Finsupp.single_eq_of_ne (show m≠k from fun e => hn (e.symm ▸ hk)),
    zero_add] at he

end Cone
end TraceIndex
