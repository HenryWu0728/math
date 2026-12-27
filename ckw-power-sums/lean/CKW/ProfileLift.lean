module

public import CKW.ProfileClosed

@[expose] public section
noncomputable section
namespace CKW.Profile
open scoped NNReal
open ValuativeRel IsLocalRing

private theorem unit_period {K : Type*} [NormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K]
    (h3 : ‖(3:K)‖₊ < 1) (x : K) (hx : ‖x‖₊=1) :
    ∃ n : ℕ, 0<n ∧ ‖x^n-1‖₊ < 1 := by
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
  let X : 𝒪[K] := ⟨x,hv.le_one_iff_le_one.mpr hx.le⟩
  have nx : residue 𝒪[K] X ≠ 0 := by
    rw [Ne,residue_eq_zero_iff]
    intro e
    exact (Valuation.mem_maximalIdeal_iff K (valuation K) |>.mp e).ne
      (hv.eq_one_iff_eq_one.mpr (show v x=1 from hx))
  let _ := Fintype.ofFinite (ResidueField 𝒪[K])
  let n := Fintype.card (ResidueField 𝒪[K])-1
  refine ⟨n,Nat.sub_pos_of_lt Fintype.one_lt_card,?_⟩
  have e : residue 𝒪[K] (X^n-1)=0 := by
    rw [map_sub,map_pow,map_one,FiniteField.pow_card_sub_one_eq_one _ nx,sub_self]
  rw [residue_eq_zero_iff] at e
  replace e := (Valuation.mem_maximalIdeal_iff K (valuation K)).mp e
  change valuation K ((valuation K).valuationSubring.subtype (X^n-1)) < 1 at e
  rw [map_sub,map_pow,map_one] at e
  exact hv.lt_one_iff_lt_one.mp e

private theorem residue_period {a : F} (ha : a ≠ 0) :
    ∃ n : ℕ, ¬3∣n ∧ a^n=1 := by
  obtain ⟨x,ex⟩ := (show Function.Surjective rd from residue_surjective) a
  subst a
  let L := IntermediateField.adjoin ℚ_[3] ({(x:K₃)} : Set K₃)
  have : FiniteDimensional ℚ_[3] L := IntermediateField.finiteDimensional_adjoin
    (fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let : NormedSpace ℚ_[3] L := ⟨fun a z ↦ norm_smul_le a (z : K₃)⟩
  have : ProperSpace L := FiniteDimensional.proper ℚ_[3] L
  let X : L := ⟨(x:K₃),IntermediateField.subset_adjoin _ _ (by simp)⟩
  have h3 : ‖(3:L)‖₊ < 1 := by
    change ‖L.val (3:L)‖₊ < 1
    rw [map_ofNat]
    have hv := PadicAlgCl.valuation_p 3
    norm_num at hv
    rw [hv]
    norm_num
  obtain ⟨n,hn,he⟩ := unit_period h3 X ((rd_ne x).mp ha)
  change ‖L.val (X^n-1)‖₊ < 1 at he
  rw [map_sub,map_pow,map_one] at he
  have h : rd x ^ n = 1 := by
    rw [← map_pow,← map_one rd,← sub_eq_zero,← map_sub,rd_zero]
    change ‖O.subtype (x^n-1)‖₊ < 1
    rw [map_sub,map_pow,map_one]
    exact he
  obtain ⟨k,d,hd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
  refine ⟨d,hd,?_⟩
  rw [mul_comm,pow_mul] at h
  have hp : (rd x^d-1)^(3^k)=0 := by rw [sub_pow_expChar_pow,h,one_pow,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp)

theorem torsion_lift {a : F} (ha : a ≠ 0) :
    ∃ α : O, rd α=a ∧ ∃ n : ℕ, ¬3∣n ∧ α^n=1 := by
  obtain ⟨n,hn,e⟩ := residue_period ha
  obtain ⟨α,hα,h⟩ := root_lift (n:=n) (by omega) 1 a (by rw [map_one,e])
  exact ⟨α,hα,n,hn,h⟩

/-- Prescribe both residues and the exact parameter equation. -/
theorem lift_pair {m H : ℕ} (hm : ¬3∣m) (hH : 0<H)
    {ξ η z : F} (hx : ξ≠0) (_hy : η≠0) (hz : z≠0) (he : 1+ξ^m+η^m=0) :
    ∃ x y α Z : O, rd x=ξ ∧ rd y=η ∧ rd α=ξ^m ∧ rd Z=z ∧ S x y m=0 ∧
      (x^m-α)^H=3*Z ∧ (∃ n:ℕ, ¬3∣n ∧ α^n=1) ∧ (∃ n:ℕ, ¬3∣n ∧ Z^n=1) := by
  obtain ⟨α,hα,u⟩ := torsion_lift (pow_ne_zero m hx)
  obtain ⟨Z,hZ,v⟩ := torsion_lift hz
  have h3 : (3:F)=0 := by exact CharP.cast_eq_zero F 3
  obtain ⟨T,hT,et⟩ := root_lift hH (3*Z) 0 (by rw [map_mul,map_ofNat,h3,zero_mul,zero_pow hH.ne'])
  obtain ⟨x,rx,ex⟩ := root_lift (n:=m) (by omega) (α+T) ξ (by rw [map_add,hα,hT,add_zero])
  obtain ⟨y,ry,ey⟩ := root_lift (n:=m) (by omega) (-(1+x^m)) η
    (by rw [map_neg,map_add,map_one,map_pow,rx];linear_combination -he)
  exact ⟨x,y,α,Z,rx,ry,hα,hZ,by rw [S,ey,add_neg_cancel],by rw [ex,add_sub_cancel_left,et],u,v⟩
end CKW.Profile
