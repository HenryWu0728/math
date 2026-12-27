module
public import CKW.ProfileRing
public import CKW.ProfileDigit

@[expose] public section
noncomputable section
namespace CKW.Profile
open ValuativeRel IsLocalRing
open scoped NNReal

/-- Compare the integral depths on a finite extension with the absolute
valuation and reduction on the algebraic closure. -/
structure Bridge {R k : Type} [CommRing R] [IsDomain R] [Field k]
    (D : Place R k) (i : R →+* O) (j : k →+* F) : Prop where
  inj : Function.Injective i
  comm : ∀ x, rd (i x) = j (D.rd x)

theorem finite_stage (a b c d : O) {P : Prop}
    (use : ∀ {R k : Type} [CommRing R] [IsDomain R] [Field k] [CharP k 3] [PerfectRing k 3]
      [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
      (D : Place R k) (i : R →+* O) (j : k →+* F), Bridge D i j →
      ∀ x y u v, i x=a → i y=b → i u=c → i v=d → P) : P := by
  let E : Set K₃ := {(a:K₃),(b:K₃),(c:K₃),(d:K₃)}
  have : E.Finite := by simp [E]
  let L := IntermediateField.adjoin ℚ_[3] E
  have : FiniteDimensional ℚ_[3] L := IntermediateField.finiteDimensional_adjoin
    (S:=E) (fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let : NormedSpace ℚ_[3] L := ⟨fun x z ↦ norm_smul_le x (z : K₃)⟩
  have : ProperSpace L := FiniteDimensional.proper ℚ_[3] L
  let : Valued L ℝ≥0 := NormedField.toValued
  let : ValuativeRel L := .ofValuation (Valued.v (R:=L) (Γ₀:=ℝ≥0))
  let v := (Valued.v (R:=L) (Γ₀:=ℝ≥0))
  have : v.Compatible := .ofValuation v
  have hv := isEquiv (valuation L) v
  have hlt : valuation L 3 < 1 := by
    apply hv.lt_one_iff_lt_one.mpr
    change ‖L.val (3:L)‖₊ < 1
    rw [map_ofNat]
    have h := PadicAlgCl.valuation_p 3
    norm_num at h
    rw [h]
    norm_num
  have : ValuativeRel.IsNontrivial L := ⟨⟨valuation L 3,by simp,hlt.ne⟩⟩
  have : IsValuativeTopology L :=
    .of_mem_nhds_zero_iff_vle v (fun {_} ↦ Valued.mem_nhds_zero)
  have : IsNonarchimedeanLocalField L := ⟨⟩
  let inc := L.val.toRingHom.comp (valuation L).valuationSubring.subtype
  let i : 𝒪[L] →+* O := inc.codRestrict O fun x => hv.le_one_iff_le_one.mp x.property
  let j : ResidueField 𝒪[L] →+* F :=
    Ideal.Quotient.lift (maximalIdeal 𝒪[L]) (rd.comp i) fun x hx =>
      (rd_zero _).mpr (hv.lt_one_iff_lt_one.mp
        ((Valuation.mem_maximalIdeal_iff L (valuation L)).mp hx))
  have : CharP (ResidueField 𝒪[L]) 3 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
    apply j.injective
    rw [map_natCast,map_zero,CharP.cast_eq_zero F 3]
  have : PerfectRing (ResidueField 𝒪[L]) 3 := by infer_instance
  obtain ⟨D,hD⟩ := dvrPlace 𝒪[L]
  have br : Bridge D i j := by
    refine ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg O.subtype h)),fun x => ?_⟩
    rw [hD];rfl
  let z (w : O) (h : (w:K₃) ∈ E) : 𝒪[L] :=
    ⟨⟨w,IntermediateField.subset_adjoin _ _ h⟩,hv.le_one_iff_le_one.mpr w.property⟩
  exact use D i j br (z a (by simp [E])) (z b (by simp [E]))
    (z c (by simp [E])) (z d (by simp [E])) rfl rfl rfl rfl

namespace Bridge
variable {R k : Type} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {i : R →+* O} {j : k →+* F}
variable (br : Bridge D i j)
include br

lemma log_norm {x : R} {n : ℕ} (ex : D.Ex x n) :
    Real.log ‖(O.subtype.comp i) x‖ = n * Real.log ‖(O.subtype.comp i) D.π‖ := by
  obtain ⟨u,hu,rfl⟩ := ex
  have un : ‖(O.subtype.comp i) u‖ = 1 := by
    have h : rd (i u) ≠ 0 := by rw [br.comm];exact (map_ne_zero_iff j j.injective).mpr hu
    exact congrArg NNReal.toReal ((rd_ne _).mp h)
  rw [map_mul,map_pow,norm_mul,norm_pow,un,mul_one,Real.log_pow]

theorem value {x : R} {n : ℕ} (ex : D.Ex x n) :
    v3 ((O.subtype.comp i) x) = ↑((n:ℝ)/D.e) := by
  have hn : (O.subtype.comp i) x ≠ 0 :=
    (map_ne_zero_iff _ (Subtype.val_injective.comp br.inj)).mpr ex.ne
  have h3 : Real.log ‖(3:K₃)‖ < 0 := by rw [three_norm];exact Real.log_neg (by norm_num) (by norm_num)
  have h := br.log_norm D.at_three
  rw [map_ofNat] at h
  rw [v3,ite_eq_right hn,br.log_norm ex,WithTop.coe_eq_coe,
    div_eq_div_iff h3.ne (Nat.cast_ne_zero.mpr D.ep.ne'),h]
  ring

theorem depth (x : R) (n : ℕ) :
    ↑((n:ℝ)/D.e) ≤ v3 ((O.subtype.comp i) x) ↔ D.Lo x n := by
  by_cases hx : x=0
  · subst x
    rw [map_zero,v3,ite_eq_left rfl]
    exact iff_of_true le_top (D.lzero _)
  obtain ⟨m,ex⟩ := D.at_some hx
  rw [br.value ex,WithTop.coe_le_coe,div_le_div_iff_of_pos_right (Nat.cast_pos.mpr D.ep),
    Nat.cast_le]
  exact ⟨ex.lo.down,ex.le⟩

end Bridge

end CKW.Profile
