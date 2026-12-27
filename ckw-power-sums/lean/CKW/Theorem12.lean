module

public import CKW.LocalIndices
public import CKW.ProfileBridge

@[expose] public section

/-!
# The local obstruction for exact zeros (Theorem 1.2)

The proof works with arbitrary positive, pairwise distinct indices.
The finite extension is used only to pass to its discrete valuation ring.
-/

noncomputable section
namespace CKW

private theorem log_three_ne : Real.log ‖(3 : K₃)‖ ≠ 0 := by
  rw [three_norm]
  exact (Real.log_neg (by norm_num) (by norm_num)).ne

/-- A unit for the normalized additive valuation has norm one, and conversely. -/
theorem v3_zero_iff (x : K₃) : v3 x = 0 ↔ ‖x‖ = 1 := by
  by_cases h : x = 0
  · subst x; simp [v3]
  rw [v3,ite_eq_right h,← WithTop.coe_zero,WithTop.coe_eq_coe,div_eq_zero_iff,
    or_iff_left log_three_ne,Real.log_eq_zero]
  have hp := norm_pos_iff.mpr h
  simp only [hp.ne',false_or,show ‖x‖ ≠ -1 by linarith,or_false]

open Profile in
/-- On positive integers the normalized valuation is the multiplicity of three. -/
theorem v3_natCast {n : ℕ} (hn : 0 < n) :
    v3 (n : K₃) = ↑(vIndex n : ℝ) := by
  obtain ⟨q,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
  have unit : rd (d : O) ≠ 0 := by
    rw [map_natCast]
    exact mt (CharP.cast_eq_zero_iff F 3 d).mp hd
  have nd : ‖(d : K₃)‖ = 1 := by
    have h := congrArg NNReal.toReal ((rd_ne _).mp unit)
    change ‖O.subtype (d : O)‖ = 1 at h
    rwa [map_natCast] at h
  rw [v3,ite_eq_right (Nat.cast_ne_zero.mpr hn.ne'),eq,mul_comm,(core_aux hd q).1]
  push_cast
  rw [norm_mul,nd,one_mul,norm_pow,Real.log_pow,mul_div_cancel_right₀ _ log_three_ne]
  norm_cast

variable {a b c : ℕ} {x y : K₃}
open Profile

/-- Norm-one formulation, with no assumptions on the order of the indices. -/
theorem equal_unit_indices (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (za : S x y a = 0) (zb : S x y b = 0) (zc : S x y c = 0) :
    vIndex a = vIndex b ∧ vIndex b = vIndex c := by
  have hx' : ‖x‖₊ = 1 := NNReal.eq hx
  have hy' : ‖y‖₊ = 1 := NNReal.eq hy
  let X : O := ⟨x,hx'.le⟩
  let Y : O := ⟨y,hy'.le⟩
  refine finite_stage X Y 0 0 ?_
  intro R k _ _ _ _ _ _ _ D i j br u v _ _ hu hv _ _
  have nu : D.rd u ≠ 0 := by
    rw [← map_ne_zero_iff j j.injective,← br.comm,hu]
    exact (rd_ne _).mpr hx'
  have nv : D.rd v ≠ 0 := by
    rw [← map_ne_zero_iff j j.injective,← br.comm,hv]
    exact (rd_ne _).mpr hy'
  have lift_zero (n : ℕ) (h : S x y n = 0) : S u v n = 0 := by
    apply br.inj
    rw [S,map_add,map_add,map_one,map_pow,map_pow,hu,hv,map_zero]
    exact Subtype.ext h
  exact D.equal_indices nu nv ap bp cp ab ac bc (lift_zero _ za) (lift_zero _ zb) (lift_zero _ zc)

/-- Theorem 1.2. At fixed 3-adic units, three distinct positive zero
indices have the same 3-adic valuation. -/
theorem theorem_1_2 (hx : v3 x = 0) (hy : v3 y = 0)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (za : S x y a = 0) (zb : S x y b = 0) (zc : S x y c = 0) :
    v3 (a : K₃) = v3 (b : K₃) ∧ v3 (b : K₃) = v3 (c : K₃) := by
  obtain ⟨e,f⟩ := equal_unit_indices ((v3_zero_iff x).mp hx) ((v3_zero_iff y).mp hy)
    ap bp cp ab ac bc za zb zc
  rw [v3_natCast ap,v3_natCast bp,v3_natCast cp,e,f]
  exact ⟨rfl,rfl⟩

end CKW
