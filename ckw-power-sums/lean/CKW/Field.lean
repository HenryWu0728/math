module

public import CKW.DVR
public import CKW.Units
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section
namespace CKW
variable {a b c : ℕ}

open ValuativeRel IsLocalRing
open scoped NNReal
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [ProperSpace K]

theorem small_field (h : Degrees a b c) (hd : 6 ∣ a*b*c) (h3 : ‖(3:K)‖₊ < 1)
    (x y : K) (hx : ‖x‖₊ ≤ 1) (hy : ‖y‖₊ ≤ 1)
    (ha : S x y a=0) (hb : S x y b=0) (hc : S x y c=0) : False := by
  let : Valued K ℝ≥0 := NormedField.toValued
  let : ValuativeRel K := .ofValuation (Valued.v (R:=K) (Γ₀:=ℝ≥0))
  let v := (Valued.v (R:=K) (Γ₀:=ℝ≥0))
  have : v.Compatible := .ofValuation v
  have hv := isEquiv (valuation K) v
  have hlt : valuation K 3 < 1 := hv.lt_one_iff_lt_one.mpr h3
  have : ValuativeRel.IsNontrivial K :=
    ⟨⟨valuation K 3,by simp,hlt.ne⟩⟩
  have : IsValuativeTopology K :=
    .of_mem_nhds_zero_iff_vle v (fun {_} ↦ Valued.mem_nhds_zero)
  have : IsNonarchimedeanLocalField K := ⟨⟩
  have : CharP (ResidueField 𝒪[K]) 3 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
    rw [← map_natCast (residue 𝒪[K]),residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff K (valuation K)).mpr
    change valuation K ((valuation K).valuationSubring.subtype (3:𝒪[K])) < 1
    rw [map_ofNat];exact hlt
  have : PerfectRing (ResidueField 𝒪[K]) 3 := by infer_instance
  obtain ⟨D,_⟩ := dvrPlace 𝒪[K]
  let X : 𝒪[K] := ⟨x,hv.le_one_iff_le_one.mpr hx⟩
  let Y : 𝒪[K] := ⟨y,hv.le_one_iff_le_one.mpr hy⟩
  exact D.integral h hd X Y (Subtype.ext ha) (Subtype.ext hb) (Subtype.ext hc)

theorem normed (h : Degrees a b c) (hd : 6 ∣ a*b*c) (h3 : ‖(3:K)‖₊ < 1)
    (x y : K) (ha : S x y a=0) (hb : S x y b=0) (hc : S x y c=0) : False := by
  have aux (x y : K) (h1 : 1 < ‖x‖₊) (h2 : ‖y‖₊ ≤ ‖x‖₊)
      (ha : S x y a=0) (hb : S x y b=0) (hc : S x y c=0) : False := by
    have hp : 0 < ‖x‖₊ := zero_lt_one.trans h1
    have hx : x ≠ 0 := by intro e;rw [e,nnNorm_zero] at hp;exact lt_irrefl _ hp
    have fix (j : ℕ) (hj : S x y j=0) : S (1/x) (y/x) j=0 := by
      unfold S at *
      rw [div_pow,div_pow,one_pow]
      field_simp
      linear_combination hj
    exact small_field h hd h3 _ _ (by rw [nnNorm_div,nnNorm_one]; exact (div_le_one hp).mpr h1.le)
      (by rw [nnNorm_div];exact (div_le_one hp).mpr h2) (fix _ ha) (fix _ hb) (fix _ hc)
  rcases le_total ‖y‖₊ ‖x‖₊ with hl|hl
  · rcases le_or_gt ‖x‖₊ 1 with he|he
    · exact small_field h hd h3 x y he (hl.trans he) ha hb hc
    exact aux x y he hl ha hb hc
  rcases le_or_gt ‖y‖₊ 1 with he|he
  · exact small_field h hd h3 x y (hl.trans he) he ha hb hc
  exact aux y x he hl (by unfold S at *;linear_combination ha)
    (by unfold S at *;linear_combination hb) (by unfold S at *;linear_combination hc)

theorem padic (h : Degrees a b c) (hd : 6 ∣ a*b*c) (x y : PadicAlgCl 3)
    (ha : S x y a=0) (hb : S x y b=0) (hc : S x y c=0) : False := by
  let L := IntermediateField.adjoin ℚ_[3] ({x,y} : Set (PadicAlgCl 3))
  have : FiniteDimensional ℚ_[3] L := IntermediateField.finiteDimensional_adjoin
    (fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let : NormedSpace ℚ_[3] L := ⟨fun a z ↦ norm_smul_le a (z : PadicAlgCl 3)⟩
  have : ProperSpace L := FiniteDimensional.proper ℚ_[3] L
  let X : L := ⟨x,IntermediateField.subset_adjoin _ _ (by simp)⟩
  let Y : L := ⟨y,IntermediateField.subset_adjoin _ _ (by simp)⟩
  have h3 : ‖(3:L)‖₊ < 1 := by
    change ‖L.val (3:L)‖₊ < 1
    rw [map_ofNat]
    have hv := PadicAlgCl.valuation_p 3
    norm_num at hv
    rw [hv]
    norm_num
  exact normed h hd h3 X Y (Subtype.ext ha) (Subtype.ext hb) (Subtype.ext hc)
