module
public import MSW.BezHilbert

@[expose] public section
noncomputable section
namespace MSW.Bez
open MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra

variable {a b c n : ℕ} {A B C H p : P4}
variable {I J : Ideal P4}

/-!
# A homogeneous Bézout lemma

A degree-one form whose kernel avoids the projective complete
intersection provides an affine chart. Its coordinate ring is the union
of an ascending chain of subspaces of eventually constant dimension.
-/

lemma section_hilb (hi : I.IsHomogeneous (homogeneousSubmodule (Fin 4) ℂ))
    (hd : H.IsHomogeneous 1) (reg : Regular I H) (n : ℕ) :
    hilb (Ideal.span {H-1} ⊔ I) n = hilb I n := by
  let h := (le_sup_right : I ≤ Ideal.span {H-1} ⊔ I)
  have inj : Function.Injective (push h n) := by
    rw [←LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨p,hp,he⟩ := mem_piece.mp x.property
    rw [push_apply h x he,Ideal.Quotient.eq_zero_iff_mem] at hx
    apply Subtype.ext
    exact he.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hc_section hi hd reg hp hx))
  have hh := LinearMap.finrank_range_of_inj inj
  rw [range_push] at hh
  exact hh

lemma section_mono (hd : H.IsHomogeneous 1) (hm : H-1 ∈ J) :
    Monotone (piece J) := by
  apply monotone_nat_of_le_succ
  intro i x hx
  obtain ⟨f,hf,rfl⟩ := mem_piece.mp hx
  have eq : Ideal.Quotient.mk J H = 1 := by
    rw [← map_one (Ideal.Quotient.mk J),Ideal.Quotient.eq]
    exact hm
  exact mem_piece.mpr ⟨_,hf.mul hd,by rw [map_mul,eq,mul_one]⟩

lemma chart_rank (hd : H.IsHomogeneous 1) (hm : H-1 ∈ J) {r m : ℕ}
    (hr : ∀ n : ℕ, m ≤ n → hilb J n = r) :
    Module.Finite ℂ (P4 ⧸ J) ∧ finrank ℂ (P4 ⧸ J) = r := by
  have hle (i : ℕ) : piece J i ≤ piece J m := by
    rcases le_total i m with h|h
    · exact section_mono hd hm h
    have hf : finrank ℂ (piece J i) ≤ finrank ℂ (piece J m) :=
      le_of_eq ((hr i h).trans (hr m le_rfl).symm)
    exact (Submodule.eq_of_le_of_finrank_le (section_mono hd hm h) hf).ge
  have ht : piece J m = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [←sum_homogeneousComponent p,map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ hle i ?_
    exact mem_piece.mpr ⟨_,homogeneousComponent_isHomogeneous _ _,rfl⟩
  constructor
  · apply Module.Finite.of_surjective (piece J m).subtype
    rw [←LinearMap.range_eq_top,Submodule.range_subtype]
    exact ht
  · have h := hr m le_rfl
    unfold hilb at h
    rwa [ht,finrank_top] at h

end MSW.Bez

namespace MSW
open MvPolynomial Bez

/-- Bézout in a chart containing every point of the intersection. No
transversality assumption is needed, so the rank counts multiplicities. -/
theorem bezout {a b c : ℕ} (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {A B C H : MvPolynomial (Fin 4) ℂ} (hA : A.IsHomogeneous a)
    (hB : B.IsHomogeneous b) (hC : C.IsHomogeneous c) (hH : H.IsHomogeneous 1)
    (zero : ∀ v : Fin 4 → ℂ, eval v A = 0 → eval v B = 0 → eval v C = 0 → eval v H = 0 → v = 0) :
    (∀ p, H*p ∈ Ideal.span {A,B,C} → p ∈ Ideal.span {A,B,C}) ∧
    Module.Finite ℂ (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span {A,B,C,H-1}) ∧
    Module.finrank ℂ (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span {A,B,C,H-1}) = a*b*c := by
  obtain ⟨ra,rb,rc,rh⟩ := regular_all hA hB hC hH hb hc zero
  refine ⟨rh, chart_rank (m:=a+b+c) hH (Ideal.subset_span (by simp)) ?_⟩
  intro n hn
  rw [add_four,section_hilb (homogeneous_ideal_triple hA hB hC) hH rh]
  exact hilb_stable hA hB hC ra rb rc n hn

end MSW

