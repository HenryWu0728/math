module

public import CKW.Indices
public import CKW.Field

@[expose] public section

noncomputable section
namespace CKW
variable {a b c : ℕ}

abbrev K₃ := PadicAlgCl 3
def scale (s : ℕ) := max 5 (3*(s+1))

lemma depth_of_cube {R k : Type*} [CommRing R] [IsDomain R] [Field k] {D : Place R k}
    {x z : R} {s : ℕ} (hz : D.rd z=0) (h : x^3=3^scale s*z) : D.Lo x (D.prec s) := by
  by_cases hx : x=0
  · rw [hx];exact D.lzero _
  obtain ⟨n,hn⟩ := D.at_some hx
  have h' := (hn.pow 3).le (by rw [h];exact (D.at_three.lo.pow (scale s)).mul (D.small hz))
  have a := Nat.mul_le_mul_left D.e (show 5 ≤ scale s from le_max_left _ _)
  have b := Nat.mul_le_mul_left D.e (show 3*(s+1) ≤ scale s from le_max_right _ _)
  rw [mul_left_comm] at b
  apply hn.lo.down
  unfold Place.prec Place.cut;omega

open ValuativeRel IsLocalRing
open scoped NNReal
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [ProperSpace K]

theorem bound_field (ha : 0<a) (ab : a<b) (bc : b<c) (hm : Mixed a b c)
    (h3 : ‖(3:K)‖₊ < 1) (x y : K) (hx : ‖x‖₊ = 1) (hy : ‖y‖₊ = 1)
    (za : ‖S x y a‖^3 < ‖(3:K)‖^scale (spacing a b c))
    (zb : ‖S x y b‖^3 < ‖(3:K)‖^scale (spacing a b c))
    (zc : ‖S x y c‖^3 < ‖(3:K)‖^scale (spacing a b c)) : False := by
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
  obtain ⟨D,hD⟩ := dvrPlace 𝒪[K]
  let X : 𝒪[K] := ⟨x,hv.le_one_iff_le_one.mpr hx.le⟩
  let Y : 𝒪[K] := ⟨y,hv.le_one_iff_le_one.mpr hy.le⟩

  have unit (z : 𝒪[K]) (h : ‖(z:K)‖₊=1) : D.rd z ≠ 0 := by
    rw [hD,Ne,residue_eq_zero_iff]
    intro hz
    exact (Valuation.mem_maximalIdeal_iff K (valuation K) |>.mp hz).ne
      (hv.eq_one_iff_eq_one.mpr (show v (z:K)=1 from h))
  let s := spacing a b c
  have low (j : ℕ) (hj : ‖S x y j‖^3 < ‖(3:K)‖^scale s) : D.Lo (S X Y j) (D.prec s) := by
    let r := (S x y j)^3 / (3:K)^scale s
    have hr : valuation K r < 1 := by
      apply hv.lt_one_iff_lt_one.mpr
      change ‖r‖ < (1:ℝ)
      rw [show r=(S x y j)^3 / (3:K)^scale s by rfl,norm_div,norm_pow,norm_pow]
      exact (div_lt_one (pow_pos (norm_pos_iff.mpr (by norm_num : (3:K)≠0)) _)).mpr hj
    let z : 𝒪[K] := ⟨r,hr.le⟩
    apply depth_of_cube (z:=z)
    · rw [hD,residue_eq_zero_iff];exact (Valuation.mem_maximalIdeal_iff K (valuation K)).mpr hr
    · apply Subtype.ext
      change (S x y j)^3 = (3:K)^scale s*r
      exact (mul_div_cancel₀ _ (by positivity : (3:K)^scale s ≠ 0)).symm
  exact Place.no_near D.adjust_complete ha ab bc hm (gap_sep ab (le_max_left _ _))
    (gap_sep (ab.trans bc) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (gap_sep bc (le_trans (le_max_right _ _) (le_max_right _ _)))
    (unit X hx) (unit Y hy) (low a za) (low b zb) (low c zc)

open scoped Classical
def v3 (x : K₃) : WithTop ℝ :=
  if x=0 then ⊤ else ↑(Real.log ‖x‖ / Real.log ‖(3:K₃)‖)

def threshold (s : ℕ) : ℝ := max (5/3 : ℝ) (1+(s:ℝ))

theorem three_norm : ‖(3:K₃)‖ = 1/3 := by
  have h := PadicAlgCl.valuation_p 3
  norm_num at h
  change ((‖(3:K₃)‖₊:ℝ≥0):ℝ)=_
  rw [h];norm_num

theorem normal : v3 3 = 1 := by
  have h : Real.log ‖(3:K₃)‖ < 0 := by rw [three_norm];exact Real.log_neg (by norm_num) (by norm_num)
  rw [v3,ite_eq_right (by norm_num : (3:K₃)≠0),div_self h.ne];rfl

lemma scale_real (s : ℕ) : (scale s:ℝ)=3*threshold s := by
  unfold scale threshold
  push_cast
  rcases le_total (5/3:ℝ) (1+s) with h|h
  · rw [max_eq_right h,max_eq_right (by linarith)];ring
  · rw [max_eq_left h,max_eq_left (by linarith)];ring

theorem v3_gt {s : ℕ} {u : K₃} :
    (threshold s : WithTop ℝ) < v3 u ↔ ‖u‖^3 < ‖(3:K₃)‖^scale s := by
  have p : 0 < ‖(3:K₃)‖ := by rw [three_norm];norm_num
  have h := Real.log_neg p (by rw [three_norm];norm_num)
  by_cases hu : u=0
  · subst u;simp [v3,pow_pos p]
  rw [v3,ite_eq_right hu,WithTop.coe_lt_coe,lt_div_iff_of_neg h,
    ← Real.log_lt_log_iff (pow_pos (norm_pos_iff.mpr hu) _) (pow_pos p _),
    Real.log_pow,Real.log_pow,scale_real]
  push_cast
  constructor <;> intro e <;> linarith

theorem v3_ge {s : ℕ} {u : K₃} :
    (threshold s : WithTop ℝ) ≤ v3 u ↔ ‖u‖^3 ≤ ‖(3:K₃)‖^scale s := by
  have p : 0 < ‖(3:K₃)‖ := by rw [three_norm];norm_num
  have h := Real.log_neg p (by rw [three_norm];norm_num)
  by_cases hu : u=0
  · subst u;simp [v3,(pow_pos p _).le]
  rw [v3,ite_eq_right hu,WithTop.coe_le_coe,le_div_iff_of_neg h,
    ← Real.log_le_log_iff (pow_pos (norm_pos_iff.mpr hu) _) (pow_pos p _),
    Real.log_pow,Real.log_pow,scale_real]
  push_cast
  constructor <;> intro e <;> linarith

/-- Theorem 6.1, upper bound. The three indices are listed in increasing order. -/
theorem bound (ha : 0<a) (ab : a<b) (bc : b<c) (hm : Mixed a b c)
    (x y : K₃) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    min (v3 (S x y a)) (min (v3 (S x y b)) (v3 (S x y c))) ≤ ↑(threshold (spacing a b c)) := by
  by_contra! h
  rw [lt_min_iff,lt_min_iff,v3_gt,v3_gt,v3_gt] at h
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

  exact bound_field ha ab bc hm h3 X Y (NNReal.eq hx) (NNReal.eq hy) h.1 h.2.1 h.2.2
