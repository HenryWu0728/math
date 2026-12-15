import ConePolynomial
import Cokernel
namespace TraceIndex
namespace Cone
variable {S : TraceIndex.Semigroup} {K : Type} [Field K] {s : Shape}
  {q a d b : ℕ} {m n k : Mon}


theorem ban_mem (h : Ban s m) (k : Mon) (c : K) :
    term (plus k m) c ∈ definingIdeal s K := by
  have gen : term m (1 : K) ∈ definingIdeal s K :=
    Ideal.subset_span (show term m (1 : K) ∈ Relations s K from .inl ⟨m,h,rfl⟩)
  have hm := Ideal.mul_mem_left (definingIdeal s K) (term k c) gen
  rwa [term_mul,mul_one] at hm

theorem tie_mem (ht : s.tie) (k : Mon) (c : K) :
    term (plus k (topY s)) c - term (plus k (topZ s)) c ∈ definingIdeal s K := by
  have gen : term (topY s) 1-term (topZ s) 1 ∈ definingIdeal s K :=
    Ideal.subset_span (show term (topY s) 1-term (topZ s) 1 ∈ Relations s K from .inr ⟨ht,rfl⟩)
  have hm := Ideal.mul_mem_left (definingIdeal s K) (term k c) gen
  rwa [mul_sub,term_mul,term_mul,mul_one] at hm

theorem killed_mem (M : Model S s) (h : ¬ kept s m) (c : K) :
    term m c ∈ definingIdeal s K := by
  obtain ⟨x,y,z⟩ := m
  rcases dead x y z h with ⟨k,m,hb,e⟩|⟨ht,rfl,hy⟩
  · rw [e]; exact ban_mem hb k c
  let k : Mon := (x,y-(s.r+1),0)
  have h1 : (x,y,0)=plus k (topY s) := by simp [k,plus,topY]; omega
  have h2 : plus k (topZ s)=plus (x+s.r,y-(s.r+2),0) (0,1,1) := by
    simp [k,plus,topZ]
    omega
  have hz : term (plus k (topZ s)) c ∈ definingIdeal s K := by
    rw [h2]
    exact ban_mem (.yz (M.collision ht).1) _ c
  rw [h1]
  simpa only [sub_add_cancel] using (definingIdeal s K).add_mem (tie_mem ht k c) hz

noncomputable def pick (s : Shape) (i : Key) : Mon := by
  classical
  exact if h : ∃ m, normal s m ∧ key s m=i then Classical.choose h else (0,0,0)

theorem pick_normal (M : Model S s) (h : normal s m) : pick s (key s m)=m := by
  classical
  have ex : ∃ n, normal s n ∧ key s n=key s m := ⟨_,h,rfl⟩
  unfold pick
  rw [dif_pos ex]
  exact normal_unique M (Classical.choose_spec ex).1 h (Classical.choose_spec ex).2

noncomputable def rebuild (s : Shape) : Coords K →+ Poly K :=
  Finsupp.liftAddHom (fun i => Finsupp.singleAddHom (pick s i))

theorem rebuild_single (s : Shape) (i : Key) (c : K) :
    rebuild s (Finsupp.single i c)=term (pick s i) c := by
  unfold rebuild
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem reduction (M : Model S s) (p : Poly K) :
    p-rebuild s (evaluate s p) ∈ definingIdeal s K := by
  induction p using poly_induction with
  | h0 => simp
  | ha f g hf hg =>
    rw [map_add,map_add,show f+g-(rebuild s (evaluate s f)+rebuild s (evaluate s g))=
      (f-rebuild s (evaluate s f))+(g-rebuild s (evaluate s g)) by abel]
    exact (definingIdeal s K).add_mem hf hg
  | hs m c =>
    by_cases h : kept s m
    · obtain ⟨n,hn,eq,diff⟩ := normalize_one M h
      rw [eval_live h,rebuild_single,eq,pick_normal M hn]
      rcases diff with rfl|⟨ht,k,rfl,rfl⟩
      · simp
      exact tie_mem ht k c
    rw [eval_dead h,map_zero,sub_zero]
    exact killed_mem M h c

theorem kernel_eq (M : Model S s) (H : ByRow q a d b s) (p : Poly K) :
    evaluate s p=0 ↔ p∈definingIdeal s K := by
  constructor
  · intro h
    have hr := reduction M p
    rwa [h,map_zero,sub_zero] at hr
  intro hp
  simpa only [one_mul] using relations_vanish M H hp 1

theorem basis_hit (M : Model S s) {i v : ℕ} (hv : Minimal S i v) (c : K) :
    ∃ p : Poly K, evaluate s p=Finsupp.single (i,v) c := by
  obtain ⟨x,y,z,h,rfl,rfl⟩ := M.spans _ _ hv
  exact ⟨term (x,y,z) c,eval_live (m:=(x,y,z)) (.inl h) c⟩

/-- Theorem 6.1 in finite coefficient coordinates. In rows A and D the
third variable is set to zero, which yields the two-variable presentation. -/
theorem theorem_6_1 (K : Type) [Field K] (hq : 2≤q) (f : Family S q a d b) :
    ∃ s, ByRow q a d b s ∧ Model S s ∧
      (∀ p : Poly K, evaluate s p=0 ↔ p∈definingIdeal s K) ∧
      (∀ i v, Minimal S i v → ∀ c : K, ∃ p : Poly K, evaluate s p=Finsupp.single (i,v) c) ∧
      ∀ i, Module.finrank K (Series.Space K (TorsionExp S i))=
        if 1≤i ∧ i≤s.t then 1 else 0 := by
  obtain ⟨s,H,M,T⟩ := models hq f
  exact ⟨s,H,M,kernel_eq M H,fun _ _ hv => basis_hit M hv,Series.torsion_dimension K T⟩

end Cone
end TraceIndex
