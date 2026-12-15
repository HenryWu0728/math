import ConeRules
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Basic
namespace TraceIndex
namespace Cone
variable {S : TraceIndex.Semigroup} {K : Type} [Field K] {s : Shape}
  {q a d b : ℕ} {m n k : Mon}

/-- Polynomials in three variables as finite formal sums of exponent triples. -/
abbrev Poly (K : Type) [Field K] := AddMonoidAlgebra K Mon
abbrev Coords (K : Type) [Field K] := Key →₀ K

noncomputable def term (m : Mon) (c : K) : Poly K := AddMonoidAlgebra.single m c

theorem term_mul (m n : Mon) (c u : K) : term m c * term n u = term (plus m n) (c*u) :=
  AddMonoidAlgebra.single_mul_single

theorem poly_induction {P : Poly K → Prop} (p : Poly K)
    (h0 : P 0) (ha : ∀ f g, P f → P g → P (f+g)) (hs : ∀ m c, P (term m c)) : P p :=
  Finsupp.induction_linear (p:=fun f : Mon →₀ K => P f) p h0 ha hs

/-- Degree and t-order of a surviving homogeneous monomial.
All collisions are summed in the coefficient field. -/
noncomputable def evaluate (s : Shape) : Poly K →+ Coords K := by
  classical
  exact Finsupp.liftAddHom (fun m : Mon =>
    if kept s m then Finsupp.singleAddHom (key s m) else (0 : K →+ Coords K))

theorem eval_live (h : kept s m) (c : K) :
    evaluate s (term m c)=Finsupp.single (key s m) c := by
  classical
  unfold evaluate term
  change Finsupp.liftAddHom _ (Finsupp.single m c)=_
  rw [Finsupp.liftAddHom_apply_single,if_pos h]
  rfl

theorem eval_dead (h : ¬ kept s m) (c : K) : evaluate s (term m c)=0 := by
  classical
  unfold evaluate term
  change Finsupp.liftAddHom _ (Finsupp.single m c)=_
  rw [Finsupp.liftAddHom_apply_single,if_neg h]
  rfl

def Relations (s : Shape) (K : Type) [Field K] : Set (Poly K) :=
  {p | (∃ m, Ban s m ∧ p=term m 1) ∨
    (s.tie ∧ p=term (topY s) 1-term (topZ s) 1)}

def definingIdeal (s : Shape) (K : Type) [Field K] : Ideal (Poly K) :=
  Ideal.span (Relations s K)

def vanishing (s : Shape) (K : Type) [Field K] : Ideal (Poly K) where
  carrier := {p | ∀ g : Poly K, evaluate s (g*p)=0}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro f g hf hg p
    rw [mul_add,map_add,hf p,hg p,zero_add]
  smul_mem' := by
    intro a f hf p
    change evaluate s (p*(a*f))=0
    rw [← mul_assoc]
    exact hf _

theorem relations_vanish (M : Model S s) (H : ByRow q a d b s) :
    definingIdeal s K ≤ vanishing s K := by
  apply Ideal.span_le.mpr
  intro p hp g
  induction g using poly_induction with
  | h0 => simp
  | ha f g hf hg => rw [add_mul,map_add,hf,hg,zero_add]
  | hs m c =>
    rcases hp with ⟨n,hn,rfl⟩|⟨ht,rfl⟩
    · rw [term_mul,eval_dead (banned (moving_bound H) hn m)]
    rw [mul_sub,map_sub,term_mul,term_mul]
    by_cases h : kept s (plus m (topY s))
    · rw [eval_live h,eval_live ((tie_live M ht m).mp h),tie_keys M ht,sub_self]
    rw [eval_dead h,eval_dead (fun h' => h ((tie_live M ht m).mpr h')),sub_self]

end Cone
end TraceIndex
