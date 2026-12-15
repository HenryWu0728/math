import Intermediate
import Consequences
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}


def adjoinModule (S : TraceIndex.Semigroup) (U : PowerSeries K → Prop) :
    Subring (PowerSeries K) where
  carrier := {f | ∀ A : Subring (PowerSeries K), ringOf S K ≤ A →
    (∀ t, U t → t∈A) → f∈A}
  zero_mem' := fun A _ _ => A.zero_mem
  add_mem' := fun h k A b c => A.add_mem (h A b c) (k A b c)
  neg_mem' := fun h A b c => A.neg_mem (h A b c)
  one_mem' := fun A _ _ => A.one_mem
  mul_mem' := fun h k A b c => A.mul_mem (h A b c) (k A b c)

theorem bounded_over (S : TraceIndex.Semigroup) :
    ∃ j, ∀ x, Over S x → Power S j x := by
  have step : ∀ n, ∃ j, ∀ x, x<n → Over S x → Power S j x := by
    intro n
    induction n with
    | zero => exact ⟨0,fun _ h => False.elim (by omega)⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      by_cases h : Over S n
      · obtain ⟨j,hj⟩ := h
        refine ⟨j+k,?_⟩
        intro x hx ho
        by_cases e : x=n
        · subst x; exact power_mono (by omega) hj
        exact power_mono (by omega) (hk _ (by omega) ho)
      exact ⟨k,fun x hx ho => hk _ (by
        have ne : x≠n := fun e => h (e ▸ ho)
        omega) ho⟩
  obtain ⟨j,hj⟩ := step (S.F+1)
  refine ⟨j,?_⟩
  intro x hx
  by_cases le : x<S.F+1
  · exact hj _ le hx
  exact ⟨0,x,pad .nil (by omega),S.conductor _ (by omega),by omega⟩

theorem over_minimal {A : Subring (PowerSeries K)} (h : ringOf S K ≤ A)
    (hc : ∀ u, Supp (Power S 1) u → u∈A) : overring S K ≤ A := by
  have all : ∀ j f, Actual S K j f → f∈A := by
    intro j
    induction j with
    | zero => exact fun _ hf => h hf
    | succ j ih =>
      intro f hf
      rw [Actual] at hf
      induction hf with
      | zero => exact A.zero_mem
      | term ht hu => exact A.mul_mem (ih _ ht) (hc _ hu)
      | add _ _ hl hr => exact A.add_mem hl hr
  obtain ⟨j,hj⟩ := bounded_over S
  intro f hf
  apply all j
  rw [actual_iff]
  exact supp_mono hj hf

def rescaleModule (S : TraceIndex.Semigroup) (α : PowerSeries K) (f : PowerSeries K) :=
  ∃ g, Supp (Power S 1) g ∧ f=α*g

/-- It suffices that the rescaled module contain 1. Its multiplier
lies in the power series ring since the original module contains 1. -/
theorem normalization {α : PowerSeries K} (one : rescaleModule S α 1) :
    adjoinModule S (rescaleModule S α) = overring S K := by
  obtain ⟨β,hβ,e⟩ := one
  have inv : α*β=1 := e.symm
  have h1 : Supp (Power S 1) (1 : PowerSeries K) := supp_one.mpr (power_zero S 1)
  have sub : ∀ f : PowerSeries K, Supp (Power S 1) f → f∈overring S K :=
    fun _ h => supp_mono (fun _ ht => ⟨1,ht⟩) h
  apply le_antisymm
  · intro f hf
    have ha := inverse_inside base_sub (sub β hβ) (show β*α=1 by rw [mul_comm,inv])
    apply hf (overring S K) base_sub
    rintro _ ⟨u,hu,rfl⟩
    exact (overring S K).mul_mem ha (sub u hu)
  intro f hf A h k
  have ha : α∈A := k α ⟨1,h1,(mul_one α).symm⟩
  have hb := inverse_inside h ha inv
  refine over_minimal h ?_ hf
  intro u hu
  have prod := A.mul_mem (k (α*u) ⟨u,hu,rfl⟩) hb
  rwa [mul_right_comm,inv,one_mul] at prod

theorem normalized_adjoin (S : TraceIndex.Semigroup) (K : Type) [Field K] :
    adjoinModule S (Supp (Power S 1) : PowerSeries K → Prop) = overring S K := by
  apply le_antisymm
  · intro f hf
    exact hf (overring S K) base_sub (fun _ h => supp_mono (fun _ ht => ⟨1,ht⟩) h)
  intro f hf A h k
  exact over_minimal h k hf

end TraceIndex.Series
