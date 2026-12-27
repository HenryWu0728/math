module

public import MSW.General
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace MSW.Recovery
open Ideal
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- A projection to one local factor, including the criterion for a map
out of the original algebra to descend to this factor. -/
structure Factor (q : R →ₐ[ℂ] S) (f : S →ₐ[ℂ] ℂ) : Prop where
  onto : Function.Surjective q
  nil : ∀ r, f r = 0 → IsNilpotent r
  kill : ∀ r, q r = 0 → ∃ s, f (q s) ≠ 0 ∧ s*r = 0

theorem unit_of_nil {r : S} {z : ℂ} (h : z ≠ 0)
    (n : IsNilpotent (r - algebraMap ℂ S z)) : IsUnit r := by
  simpa using n.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr h).map
    (algebraMap ℂ S)) (Commute.all _ _)

theorem Factor.unit {q : R →ₐ[ℂ] S} {f : S →ₐ[ℂ] ℂ} (p : Factor q f)
    (r : S) (h : f r ≠ 0) : IsUnit r :=
  unit_of_nil h (p.nil _ (by simp))

theorem Factor.descend {q : R →ₐ[ℂ] S} {f : S →ₐ[ℂ] ℂ} (p : Factor q f)
    {T : Type} [CommRing T] [Algebra ℂ T] (g : R →ₐ[ℂ] T)
    (h : ∀ r, IsNilpotent (g r - algebraMap ℂ T (f (q r)))) :
    ∃ d : S →ₐ[ℂ] T, ∀ r, d (q r) = g r := by
  have H : RingHom.ker q.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro r hr
    obtain ⟨s,hs,e⟩ := p.kill r hr
    change g r = 0
    apply (unit_of_nil hs (h s)).mul_right_inj.mp
    rw [← map_mul,e,map_zero,mul_zero]
  exact ⟨q.liftOfSurjective p.onto g H,
    fun r => DFunLike.congr_fun (AlgHom.liftOfSurjective_comp q p.onto g H) r⟩

private def point (f : R →ₐ[ℂ] ℂ) : MaximalSpectrum R :=
  ⟨RingHom.ker f.toRingHom,RingHom.ker_isMaximal_of_surjective _ fun z =>
    ⟨algebraMap ℂ R z,by simp⟩⟩

private theorem point_bij [FiniteDimensional ℂ R] :
    Function.Bijective (point (R:=R)) := by
  constructor
  · intro f g h
    ext r
    have m : r - algebraMap ℂ R (f r) ∈ (point f).asIdeal := by
      change f (r - algebraMap ℂ R (f r)) = 0
      simp
    rw [h] at m
    change g (r - algebraMap ℂ R (f r)) = 0 at m
    simp only [map_sub,AlgHom.commutes] at m
    exact (sub_eq_zero.mp m).symm
  · intro I
    let _ := Ideal.Quotient.field I.asIdeal
    let i : (R ⧸ I.asIdeal) →ₐ[ℂ] ℂ := IsAlgClosed.lift
    refine ⟨i.comp (Ideal.Quotient.mkₐ ℂ I.asIdeal),MaximalSpectrum.ext ?_⟩
    ext r
    change i (Ideal.Quotient.mk I.asIdeal r) = 0 ↔ r ∈ I.asIdeal
    rw [map_eq_zero_iff i i.injective,Ideal.Quotient.eq_zero_iff_mem]

/-- Artinian decomposition indexed by any explicit parametrization of
the complex points. It also works for a nonreduced algebra. -/
theorem decompose [FiniteDimensional ℂ R] {ι : Type} (e : ι ≃ (R →ₐ[ℂ] ℂ))
    {P : Prop}
    (use : ∀ (L : ι → Type) [∀ i, CommRing (L i)] [∀ i, Algebra ℂ (L i)]
      [∀ i, FiniteDimensional ℂ (L i)]
      (q : ∀ i, R →ₐ[ℂ] L i) (f : ∀ i, L i →ₐ[ℂ] ℂ),
      (∀ i, Factor (q i) (f i)) → (∀ i r, f i (q i r) = e i r) →
      Function.Bijective (fun r i => q i r) → P) : P := by
  classical
  let : IsArtinianRing R := .of_finite ℂ R
  let equiv := e.trans (Equiv.ofBijective point point_bij)
  let : Finite ι := .of_equiv _ equiv.symm
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_nilradical R
  let J (i : ι) := (equiv i).asIdeal ^ (n+1)
  have pair : Pairwise (Function.onFun IsCoprime J) := fun _ _ h =>
    (MaximalSpectrum.isCoprime_of_ne (equiv.injective.ne h)).pow
  have hj : (⨅ i, J i) = ⊥ := by
    unfold J
    rw [equiv.iInf_comp (g:=fun I => I.asIdeal ^ (n+1)),
      ← IsArtinianRing.nilradical_pow_eq_iInf, pow_succ,hn,zero_mul]
    rfl
  let q (i : ι) := Ideal.Quotient.mkₐ ℂ (J i)
  have bij : Function.Bijective (fun r i => q i r) := by
    let d := ((AlgEquiv.quotientBot R R).symm.trans
      (Ideal.quotientEquivAlgOfEq R hj.symm)).toRingEquiv.trans
      (Ideal.quotientInfRingEquivPiQuotient J pair)
    exact d.bijective
  have sub (i : ι) (r : R) (hr : r ∈ J i) : e i r = 0 :=
    Ideal.pow_le_self (I:=(equiv i).asIdeal) (Nat.succ_ne_zero n) hr
  let f (i : ι) := Ideal.Quotient.liftₐ (J i) (e i) (sub i)
  have ef (i : ι) (r : R) : f i (q i r) = e i r := rfl
  refine use (fun i => R ⧸ J i) q f (fun i => ⟨Ideal.Quotient.mkₐ_surjective ℂ _,?_,?_⟩) ef bij
  · intro s hs
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (J i) s
    have hr : r ∈ (equiv i).asIdeal := hs
    refine ⟨n+1, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hr _)
  · intro r hr
    obtain ⟨s,hs⟩ := bij.surjective (Pi.single i 1)
    change (fun j => q j s) = Pi.single i 1 at hs
    have hs' (j : ι) : q j s = Pi.single (M:=fun j => R ⧸ J j) i 1 j := congrFun hs j
    refine ⟨s,by rw [hs',Pi.single_eq_same,map_one]; exact one_ne_zero,bij.injective ?_⟩
    funext j
    by_cases he : j=i
    · subst j
      rw [map_mul,hr,mul_zero,map_zero]
    · rw [map_mul,hs',Pi.single_eq_of_ne he,zero_mul,map_zero]

end MSW.Recovery
