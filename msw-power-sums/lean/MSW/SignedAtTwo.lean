module

public import MSW.SignedPoint

@[expose] public section
noncomputable section
namespace MSW
open ValuativeRel IsLocalRing
open scoped NNReal
variable {a b c : ℕ}

namespace SignedExceptional

theorem map {F G : Type*} [Field F] [Field G] {x y : F}
    (p : SignedExceptional a b c x y) (f : F →+* G) :
    SignedExceptional a b c (f x) (f y) := by
  have fix {u v : F} {n : ℕ} (e : S u v n = 0) : S (f u) (f v) n = 0 := by
    simpa only [S,map_add,map_pow,map_zero,map_one] using congrArg f e
  refine ⟨(map_ne_zero_iff f f.injective).mpr p.hx, (map_ne_zero_iff f f.injective).mpr p.hy,
    by simpa only [map_inv₀] using fix p.za, fix p.zb, fix p.zc, ?_⟩
  rintro ⟨n,hn,h1,h2⟩
  exact p.nt ⟨n,hn,f.injective (by rw [map_pow,map_one,h1]),
    f.injective (by rw [map_pow,map_one,h2])⟩

theorem of_map {E F : Type*} [Field E] [Field F] (g : E →+* F) {x y : E}
    (p : SignedExceptional a b c (g x) (g y)) : SignedExceptional a b c x y := by
  have fix {u v : E} {n : ℕ} (e : S (g u) (g v) n = 0) : S u v n = 0 := by
    apply g.injective
    simpa [S] using e
  refine ⟨by intro e; exact p.hx (by rw [e,map_zero]),
    by intro e; exact p.hy (by rw [e,map_zero]),fix (by simpa only [map_inv₀] using p.za),
    fix p.zb,fix p.zc,?_⟩
  rintro ⟨n,hn,hx,hy⟩
  exact p.nt ⟨n,hn,by rw [← map_pow,hx,map_one],by rw [← map_pow,hy,map_one]⟩

open MSW.Finite

variable {F : Type*} [NormedField F] [IsUltrametricDist F] {x y : F}

private theorem no_small (ha : 0 < a) (hb : 0 < b) (hx : x ≠ 0)
    (za : S x⁻¹ y⁻¹ a = 0) (zb : S x y b = 0) : 1 ≤ ‖x‖ := by
  by_contra! lt
  have ny : ‖y‖ = 1 := by
    have h : ‖y‖^b = 1 := by
      unfold S at zb
      rw [← norm_pow,show y^b = -(1+x^b) by linear_combination zb,norm_neg,
        addLeft (by rw [norm_pow,norm_one]; exact pow_lt_one₀ (norm_nonneg _) lt hb.ne'), norm_one]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hb.ne').mp (by rwa [one_pow])
  have upper : ‖(x⁻¹)^a‖ ≤ 1 := by
    unfold S at za
    rw [show (x⁻¹)^a = -(1+(y⁻¹)^a) by linear_combination za,norm_neg]
    exact addLe norm_one.le (powerLe (by rw [norm_inv,ny,inv_one]) _)
  rw [norm_pow,norm_inv] at upper
  exact (one_lt_pow₀ (one_lt_inv₀ (norm_pos_iff.mpr hx) |>.mpr lt) ha.ne').not_ge upper

/-- Opposite signs of two indices force all three absolute values to be equal. -/
theorem units (p : SignedExceptional a b c x y) (ha : 0 < a) (hb : 0 < b) :
    ‖x‖ = 1 ∧ ‖y‖ = 1 := by
  have aux {u v : F} (hu : u ≠ 0) (za : S u⁻¹ v⁻¹ a = 0) (zb : S u v b = 0) : ‖u‖ = 1 := by
    apply le_antisymm _ (no_small ha hb hu za zb)
    have lower := no_small hb ha (inv_ne_zero hu) (y:=v⁻¹) (by simpa using zb) za
    rwa [norm_inv,one_le_inv₀ (norm_pos_iff.mpr hu)] at lower
  exact ⟨aux p.hx p.za p.zb,aux p.hy (v:=x) (by simpa [S,add_right_comm] using p.za)
    (by simpa [S,add_right_comm] using p.zb)⟩

end SignedExceptional

namespace Signed

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [ProperSpace K]

private theorem local_field (h : SignedLocalUniqueness a b c) (h2 : ‖(2:K)‖₊ < 1)
    {x y X Y : K} (hx : ‖x‖₊ = 1) (hy : ‖y‖₊ = 1) (hX : ‖X‖₊ = 1) (hY : ‖Y‖₊ = 1)
    (p : SignedExceptional a b c x y) (q : SignedExceptional a b c X Y) :
    values (c-b) x y = values (c-b) X Y := by
  let : Valued K ℝ≥0 := NormedField.toValued
  let : ValuativeRel K := .ofValuation (Valued.v (R:=K) (Γ₀:=ℝ≥0))
  let v := (Valued.v (R:=K) (Γ₀:=ℝ≥0))
  have : v.Compatible := .ofValuation v
  have hv := isEquiv (valuation K) v
  have hlt : valuation K 2 < 1 := hv.lt_one_iff_lt_one.mpr h2
  have : ValuativeRel.IsNontrivial K :=
    ⟨⟨valuation K 2,by simp,hlt.ne⟩⟩
  have : IsValuativeTopology K :=
    .of_mem_nhds_zero_iff_vle v (fun {_} ↦ Valued.mem_nhds_zero)
  have : IsNonarchimedeanLocalField K := ⟨⟩
  have : CharP (ResidueField 𝒪[K]) 2 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    rw [← map_natCast (residue 𝒪[K]),residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff K (valuation K)).mpr
    change valuation K ((valuation K).valuationSubring.subtype (2:𝒪[K])) < 1
    rw [map_ofNat]; exact hlt
  have : PerfectRing (ResidueField 𝒪[K]) 2 := by infer_instance
  obtain ⟨D,rd⟩ := dvrPlace 𝒪[K]
  let f : 𝒪[K] →+* K := (valuation K).valuationSubring.subtype
  let u (z : K) (e : ‖z‖₊ = 1) : 𝒪[K] := ⟨z,hv.le_one_iff_le_one.mpr e.le⟩
  have nz (z : K) (e : ‖z‖₊ = 1) : D.rd (u z e) ≠ 0 := by
    rw [rd,Ne,residue_eq_zero_iff]
    intro hm
    have hl := (Valuation.mem_maximalIdeal_iff K (valuation K)).mp hm
    exact e.not_lt (hv.lt_one_iff_lt_one.mp hl)
  exact h D f Subtype.val_injective _ _ _ _ (nz _ hx) (nz _ hy) (nz _ hX) (nz _ hY) p q

theorem at_two (ha : 0 < a) (hb : 0 < b) (h : SignedLocalUniqueness a b c)
    {x y u v : PadicAlgCl 2} (p : SignedExceptional a b c x y)
    (q : SignedExceptional a b c u v) : values (c-b) x y = values (c-b) u v := by
  let L := IntermediateField.adjoin ℚ_[2] ({x,y,u,v} : Set (PadicAlgCl 2))
  have : FiniteDimensional ℚ_[2] L := IntermediateField.finiteDimensional_adjoin
    (fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let : NormedSpace ℚ_[2] L := ⟨fun s z ↦ norm_smul_le s (z : PadicAlgCl 2)⟩
  have : ProperSpace L := FiniteDimensional.proper ℚ_[2] L
  let X : L := ⟨x,IntermediateField.subset_adjoin _ _ (by simp)⟩
  let Y : L := ⟨y,IntermediateField.subset_adjoin _ _ (by simp)⟩
  let U : L := ⟨u,IntermediateField.subset_adjoin _ _ (by simp)⟩
  let V : L := ⟨v,IntermediateField.subset_adjoin _ _ (by simp)⟩
  have h2 : ‖(2:L)‖₊ < 1 := by
    change ‖L.val (2:L)‖₊ < 1
    rw [map_ofNat]
    have hv := PadicAlgCl.valuation_p 2
    norm_num at hv
    rw [hv]; norm_num
  have ex := SignedExceptional.of_map L.val.toRingHom (x:=X) (y:=Y) p
  have eu := SignedExceptional.of_map L.val.toRingHom (x:=U) (y:=V) q
  have he := local_field h h2 (x:=X) (y:=Y) (X:=U) (Y:=V)
    (NNReal.eq ((p.units ha hb).1)) (NNReal.eq ((p.units ha hb).2))
    (NNReal.eq ((q.units ha hb).1)) (NNReal.eq ((q.units ha hb).2)) ex eu
  simp only [values,Prod.mk.injEq] at he ⊢
  exact ⟨congrArg Subtype.val he.1,congrArg Subtype.val he.2.1,
    congrArg Subtype.val he.2.2.1,congrArg Subtype.val he.2.2.2⟩

end Signed
end MSW
