import GradedMap
namespace TraceIndex
namespace Cone
variable {S : TraceIndex.Semigroup} {K : Type} [Field K] {s : Shape}
  {q a d b : ℕ} {m n k : Mon}
open PowerSeries Series
variable {i j v : ℕ} {f g : PowerSeries (PowerSeries K)}


theorem kept_iff (M : Model S s) :
    kept s m ↔ Active s m ∧ Minimal S (key s m).1 (key s m).2 :=
  (M.criterion _ _ _).symm

open scoped Classical

theorem coeff_actual (M : Model S s) (p : Poly K) (i v : ℕ) :
    evaluate s p (i,v) =
      if Minimal S i v then coeff K v (coeff (PowerSeries K) i (substitute s p)) else 0 := by
  classical
  induction p using poly_induction with
  | h0 => simp
  | ha f g hf hg =>
    rw [map_add,Finsupp.add_apply,hf,hg,map_add,map_add,map_add]
    split <;> simp
  | hs m c =>
    rw [substitute_term]
    by_cases h : kept s m
    · obtain ⟨a,hv⟩ := (kept_iff M).mp h
      rw [eval_live h,Finsupp.single_apply,monImage,if_pos a,coeff_C_mul_X_pow]
      by_cases hi : i=(key s m).1
      · subst i
        rw [if_pos rfl,coeff_C_mul_X_pow]
        by_cases he : v=(key s m).2
        · subst v; simp [hv]
        simp [Prod.ext_iff,he,Ne.symm he]
      simp [Prod.ext_iff,hi,Ne.symm hi]
    rw [eval_dead h,Finsupp.zero_apply,monImage]
    by_cases a : Active s m
    ·   rw [if_pos a,coeff_C_mul_X_pow]
        by_cases hi : i=(key s m).1
        · subst i
          rw [if_pos rfl,coeff_C_mul_X_pow]
          by_cases he : v=(key s m).2
          · subst v
            rw [if_neg (show ¬Minimal S (key s m).1 (key s m).2 from
              fun hv => h ((kept_iff M).mpr ⟨a,hv⟩))]
          simp [he]
        simp [hi]
    simp [a]

theorem fiber_kernel (M : Model S s) (H : ByRow q a d b s) (h : Steps S s) :
    RingHom.ker (fiberMap (K:=K) h) = definingIdeal s K := by
  classical
  ext p
  rw [RingHom.mem_ker,← kernel_eq M H]
  change Ideal.Quotient.mk (fiberIdeal S K) (gradedMap h p) = 0 ↔ _
  rw [quotient_zero]
  constructor
  · intro hz
    apply Finsupp.ext
    rintro ⟨i,v⟩
    rw [coeff_actual M,Finsupp.zero_apply]
    split
    · next hv => exact hz i v hv
    rfl
  intro hz i v hv
  have e := coeff_actual M p i v
  rw [hz,Finsupp.zero_apply,if_pos hv] at e
  exact e.symm

theorem min_bound (hv : Minimal S i v) : v≤i*S.F := by
  obtain ⟨⟨t,w,ht,hw,eq⟩,hn⟩ := hv
  by_cases pos : 0<w
  · exact False.elim (hn ⟨_,_,power_of_sum ht,⟨hw,pos⟩,eq⟩)
  have := sum_bound ht
  omega

theorem finite_lift (M : Model S s) (u : rees S K) :
    ∃ p : Poly K, ∀ i v, Minimal S i v →
      evaluate s p (i,v)=coeff K v (coeff (PowerSeries K) i u.val) := by
  classical
  obtain ⟨n,hn⟩ := u.property.1
  let A := (Finset.range n ×ˢ Finset.range (n*S.F+1)).filter (fun t => Minimal S t.1 t.2)
  let c := fun t : Key => coeff K t.2 (coeff (PowerSeries K) t.1 u.val)
  have gen : ∀ t : Key, ∃ p : Poly K, t∈A → evaluate s p=Finsupp.single t (c t) := by
    intro t
    by_cases ht : t∈A
    · obtain ⟨p,hp⟩ := basis_hit M (Finset.mem_filter.mp ht).2 (c t)
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun h => False.elim (ht h)⟩
  choose p hp using gen
  refine ⟨∑ t ∈ A, p t,?_⟩
  intro i v hv
  rw [map_sum,Finset.sum_congr (Finset.ext_iff.mpr (fun _ => Iff.rfl) : A=A)
    (fun t ht => hp t ht),Finsupp.finset_sum_apply]
  by_cases hi : i<n
  · have le := Nat.mul_le_mul_right S.F (Nat.le_of_lt hi)
    have := min_bound hv
    have mem : (i,v)∈A := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr (by omega)⟩,hv⟩
    rw [Finset.sum_eq_single_of_mem (i,v) mem]
    · simp [c]
    intro t _ ne
    simp [Finsupp.single_apply,ne]
  rw [hn i (by omega),map_zero]
  apply Finset.sum_eq_zero
  intro t ht
  have lt := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have ne : t≠(i,v) := by rintro rfl; exact hi lt
  simp [Finsupp.single_apply,ne]

theorem fiber_surjective (M : Model S s) (h : Steps S s) :
    Function.Surjective (fiberMap (K:=K) h) := by
  classical
  intro z
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p,hp⟩ := finite_lift M u
  refine ⟨p,?_⟩
  change Ideal.Quotient.mk (fiberIdeal S K) (gradedMap h p)=_
  rw [← sub_eq_zero,← map_sub,quotient_zero]
  intro i x hx
  have e := hp i x hx
  rw [coeff_actual M,if_pos hx] at e
  change coeff K x (coeff (PowerSeries K) i (substitute s p-u.val))=0
  rw [map_sub,map_sub,e,sub_self]

/-- A ring isomorphism with the actual finite-degree sum of the power
series modules, reduced in each degree modulo m times that power. -/
theorem fiber_cone_presentation (K : Type) [Field K] (hq : 2≤q) (f : Family S q a d b) :
    ∃ s, ByRow q a d b s ∧ Model S s ∧
      Nonempty ((Poly K ⧸ definingIdeal s K) ≃+* FiberCone S K) := by
  obtain ⟨s,H,M,_⟩ := models hq f
  have h := realize_steps M H hq f
  refine ⟨s,H,M,?_⟩
  rw [← fiber_kernel M H h]
  exact ⟨RingHom.quotientKerEquivOfSurjective (fiber_surjective M h)⟩

end Cone
end TraceIndex
