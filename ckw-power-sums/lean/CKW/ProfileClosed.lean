module

public import CKW.ProfileRing

@[expose] public section
noncomputable section
namespace CKW.Profile
open scoped NNReal
open Polynomial IsLocalRing

/-- Integral roots of a monic polynomial remain in the valuation ring. -/
theorem monic_splits {p : Polynomial O} (h : p.Monic) : p.Splits := by
  apply Splits.of_splits_map_of_injective O.subtype_injective (IsAlgClosed.splits _)
  intro x hx
  have hr := (mem_roots (h.map O.subtype).ne_zero).mp hx
  rw [IsRoot.def,eval_map,eval₂_eq_sum_range,Finset.sum_range_succ,
    h.coeff_natDegree,map_one,one_mul,add_eq_zero_iff_eq_neg] at hr
  refine ⟨⟨x,?_⟩,rfl⟩
  let v := Valued.v (R:=K₃) (Γ₀:=ℝ≥0)
  change v x ≤ 1
  by_contra! gt
  have e := congrArg v hr
  rw [v.map_neg,map_pow] at e
  refine ne_of_lt ?_ e
  apply v.map_sum_lt (pow_ne_zero _ (zero_lt_one.trans gt).ne')
  intro i hi
  rw [map_mul,map_pow]
  exact mul_lt_of_le_one_of_lt (show v (O.subtype (p.coeff i)) ≤ 1 from (p.coeff i).property)
    (pow_lt_pow_right₀ gt (Finset.mem_range.mp hi))

instance : IsAlgClosed F := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  have hl : p ∈ lifts rd := (lifts_iff_coeff_lifts p).mpr (fun _ => residue_surjective _)
  obtain ⟨q,e,_,hq⟩ := lifts_and_degree_eq_and_monic hl hp
  have s := (monic_splits hq).map rd
  rw [e] at s
  exact s.exists_eval_eq_zero hi.degree_pos.ne'

/-- Every prescribed residue root of a power lifts in the algebraic closure. -/
theorem root_lift {n : ℕ} (hn : 0<n) (a : O) (u : F) (hu : rd a=u^n) :
    ∃ x : O, rd x=u ∧ x^n=a := by
  let p := X^n-C a
  have hp : p.Monic := monic_X_pow_sub_C a hn.ne'
  have h : u ∈ (p.map rd).roots := by
    rw [mem_roots (hp.map rd).ne_zero,IsRoot.def]
    simp [p,hu]
  rw [(monic_splits hp).roots_map_of_ne_zero (hp.map rd).ne_zero,Multiset.mem_map] at h
  obtain ⟨x,hx,h⟩ := h
  rw [mem_roots hp.ne_zero,IsRoot.def] at hx
  exact ⟨x,h,by simpa [p,sub_eq_zero] using hx⟩

end CKW.Profile
