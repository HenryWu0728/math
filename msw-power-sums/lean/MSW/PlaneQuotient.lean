module

public import MSW.RecoveryPlane

@[expose] public section
noncomputable section
namespace MSW.Recovery
open MvPolynomial

/-- The universal plane on the chart H=1 is the quotient by the four
displayed equations, with the classes of the variables as generators. -/
theorem plane (a b c : ℕ) (A B C : ℂ) :
    let J := Ideal.span {form a A,form b B,form c C,H-1}
    let q := Ideal.Quotient.mk J
    Plane a b c A B C (q (X 0)) (q (X 1)) (q (X 2)) (q (X 3)) := by
  intro J q
  have hq (d : ℂ) : q (MvPolynomial.C d) = algebraMap ℂ (P4 ⧸ J) d := by
    rw [C_eq_algebraMap]
    exact (Ideal.Quotient.mkₐ ℂ J).commutes d
  have eqn (j : ℕ) (d : ℂ) (hj : form j d ∈ J) :
      Eqn j d (q (X 0)) (q (X 1)) (q (X 2)) (q (X 3)) := by
    have h : q (form j d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
    simpa [Eqn,form,hq,sub_eq_zero] using h
  refine ⟨⟨eqn a A (Ideal.subset_span (by simp)),eqn b B (Ideal.subset_span (by simp)),
    eqn c C (Ideal.subset_span (by simp)),?_⟩,?_,?_⟩
  · have h : q H = 1 := by
      rw [←map_one q]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
    simpa [H,hq,map_ofNat] using h
  · let π := Ideal.Quotient.mkₐ ℂ J
    have hx : Set.range (X : Fin 4 → P4) = {X 0,X 1,X 2,X 3} := by
      ext r
      simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · rintro (rfl|rfl|rfl|rfl) <;> exact ⟨_,rfl⟩
    have h := Algebra.adjoin_image ℂ π (Set.range X)
    rw [adjoin_range_X,Algebra.map_top,π.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective ℂ J),
      hx] at h
    simpa only [π,q,Ideal.Quotient.mkₐ_eq_mk,Set.image_insert_eq,Set.image_singleton] using h
  · intro S _ _ u v w s h
    let g : P4 →ₐ[ℂ] S := aeval ![u,v,w,s]
    have hz (j : ℕ) (d : ℂ) (he : Eqn j d u v w s) : g (form j d) = 0 := by
      simpa [Eqn,g,form,sub_eq_zero] using he
    have le : J ≤ RingHom.ker g.toRingHom := by
      apply Ideal.span_le.mpr
      intro r hr
      change g r = 0
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl|rfl|rfl
      · exact hz a A h.ea
      · exact hz b B h.eb
      · exact hz c C h.ec
      · simpa [g,H,sub_eq_zero,map_ofNat] using h.plane
    refine ⟨Ideal.Quotient.liftₐ J g (fun _ hr => le hr),?_,?_,?_,?_⟩
    · exact aeval_X ![u,v,w,s] 0
    · exact aeval_X ![u,v,w,s] 1
    · exact aeval_X ![u,v,w,s] 2
    · exact aeval_X ![u,v,w,s] 3

end MSW.Recovery
