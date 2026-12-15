import Rank
import Unique

namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {q : Nat}

/-- The embedding dimension counts atoms, even allowing nonmonomial generators. -/
theorem embedding_dimension (K : Type) [Field K] (S : TraceIndex.Semigroup) (v : Nat) :
    Mu S K (M S) v ↔ Count (Atom S) v := by
  constructor
  · intro hv
    obtain ⟨A,hA⟩ := atoms_exist S
    exact ⟨A,hA.1,mu_unique (atom_mu K hA) hv,hA.2⟩
  rintro ⟨A,hn,rfl,he⟩
  exact atom_mu K (A := A) ⟨hn,he⟩

/-- Theorem 1.2, both directions. In particular the right side requires
generation only. Minimality and the canonical offsets follow by sufficiency. -/
theorem theorem_1_2 (hq : 2 ≤ q) :
    (Mu S K (M S) (q+2) ∧ TraceIndexAt S K q) ↔ ∃ a d b, Family S q a d b := by
  rw [embedding_dimension,index_bridge]
  exact four_families S hq

theorem all_traces {a d b : Nat} (hq : 2 ≤ q) (h : Family S q a d b)
    (j : Nat) (hj : 1 ≤ j) (f : PowerSeries K) :
    Trace S K j f ↔ Supp (fun x => ∃ y i, Run S d j y ∧ i ≤ j ∧ x=y+i*d) f := by
  rw [trace_iff]
  unfold Supp
  simp only [trace_runs (sufficiency hq h).simple hj]
end TraceIndex.Series
