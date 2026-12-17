module

public import CKW.Bound

@[expose] public section

noncomputable section
namespace CKW
namespace Sharp
open IsUltrametricDist

abbrev O := Valued.integer K₃
abbrev inc : O →+* K₃ := (Valued.integer K₃).subtype

lemma integral (x : O) : ‖inc x‖ ≤ 1 := x.property
lemma mul_unit {x y : O} (h : ‖inc (x*y)‖ = 1) : ‖inc x‖=1 ∧ ‖inc y‖=1 := by
  rw [map_mul,norm_mul] at h
  have a := integral x
  have b := integral y
  exact ⟨le_antisymm a (by nlinarith [norm_nonneg (inc x)]),
    le_antisymm b (by nlinarith [norm_nonneg (inc y)])⟩

lemma one_small {x : O} (h : ‖inc x‖ < 1) : ‖inc (1+x)‖=1 := by
  apply le_antisymm (integral _)
  have H := norm_add_le_max (inc (1+x)) (-inc x)
  rw [map_add,map_one,add_neg_cancel_right,norm_one,norm_neg] at H
  rw [map_add,map_one]
  exact (le_max_iff.mp H).resolve_right (not_le.mpr h)

lemma norm_two : ‖(2:K₃)‖=1 := by
  have H := norm_add_le_max (3:K₃) (-2)
  rw [show (3:K₃)+ -2=1 by norm_num,norm_one,three_norm,norm_neg] at H
  exact le_antisymm (norm_natCast_le_one _ 2) ((le_max_iff.mp H).resolve_left (by norm_num))

lemma div_bound {x y : O} (h : x ∣ y) : ‖inc y‖ ≤ ‖inc x‖ := by
  obtain ⟨z,rfl⟩ := h
  rw [map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (integral z)

lemma small_cube {x : O} (h : (3:O) ∣ x^3) : ‖inc x‖ < 1 := by
  have H := div_bound h
  rw [map_pow,norm_pow,map_ofNat,three_norm] at H
  exact lt_of_not_ge (fun he ↦ by linarith [one_le_pow₀ he (n:=3)])

open Polynomial
lemma cubic (a b c : K₃) : ∃ x : K₃, x^3=a*x^2+b*x+c := by
  let q := C a*X^2+C b*X+C c
  have hq : q.natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact natDegree_mul_le.trans (by simp)
    · exact natDegree_mul_le.trans (by simp)
    · simp
  have h : (X^3-q).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];omega),natDegree_X_pow]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (X^3-q) (degree_ne_of_natDegree_ne
    (n:=0) (by omega))
  exact ⟨x, by simpa [q,IsRoot,sub_eq_zero] using hx⟩

lemma sqrt_integral (a : O) : ∃ x : O, x^2=a := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (inc a) (by decide : 0<2)
  have h := integral a
  rw [← hx,norm_pow] at h
  have hl : ‖x‖ ≤ 1 := by nlinarith
  exact ⟨⟨x,hl⟩,Subtype.ext hx⟩


lemma sixth_parameter : ∃ u : O, 2*u^3=3*(1+u)^2 := by
  obtain ⟨u,hu⟩ := cubic (3/2) 3 (3/2)
  have he : 2*u^3=3*(1+u)^2 := by linear_combination 2*hu
  have e := congrArg norm he
  rw [norm_mul,norm_two,one_mul,norm_pow,norm_mul,three_norm,norm_pow] at e
  have hl : ‖u‖ ≤ 1 := by
    by_contra! h
    have h' := norm_add_le_max (1:K₃) u
    rw [norm_one,max_eq_right h.le] at h'
    have H := pow_le_pow_left₀ (norm_nonneg _) h' 2
    nlinarith [mul_pos (sub_pos.mpr h) (sq_pos_of_pos (show 0<‖u‖ by linarith))]
  let U : O := ⟨u,hl⟩
  refine ⟨U,?_⟩
  apply (Valued.integer K₃).subtype_injective
  simp only [map_mul,map_pow,map_add,map_one,map_ofNat];exact he

lemma sixth_pair :
    ∃ x y : O, ‖inc x‖=1 ∧ ‖inc y‖=1 ∧ S x y 1=0 ∧ S x y 6=0 ∧
      (3:O) ∣ (x^3-1)^2 ∧ (3:O) ∣ (y^3-1)^2 ∧ (3:O) ∣ ((x*y)^3-1) := by
  obtain ⟨u,hu⟩ := sixth_parameter
  have h3 : (3:O) ∣ u^3 := ⟨u^3-(1+u)^2,by linear_combination -hu⟩
  obtain ⟨z,hz⟩ := sqrt_integral (1-4*(1+u))
  have hi : ‖(2:K₃)⁻¹‖ ≤ 1 := by rw [norm_inv,norm_two,inv_one]
  let w : O := ⟨(2:K₃)⁻¹,hi⟩
  have hw : 2*w=1 := by
    apply (Valued.integer K₃).subtype_injective
    rw [map_mul,map_ofNat,map_one];exact mul_inv_cancel₀ (by norm_num : (2:K₃) ≠ 0)
  let x := (z-1)*w
  let y := -1-x
  have h1 : 1+x+y=0 := by unfold y;ring
  have hx : 2*x=z-1 := by unfold x;linear_combination (z-1)*hw
  have hxy : x*y=1+u := by
    apply mul_left_cancel₀ (show (4:O) ≠ 0 by norm_num)
    unfold y
    linear_combination -(2*x+z+1)*hx-hz
  have H := mul_unit (x:=x) (y:=y) (by rw [hxy];exact one_small (small_cube h3))
  have aux (p q : O) (h : 1+p+q=0) (e : p*q=1+u) : (3:O) ∣ (p^3-1)^2 := by
    have hp : p^2+p+1+u=0 := by linear_combination p*h-e
    have hh : p^3-1=u*(1-p) := by linear_combination (p-1)*hp
    rw [hh,mul_pow,show (1-p)^2= -3*p-u by linear_combination hp]
    rw [show u^2*(-3*p-u)=3*(-u^2*p)-u^3 by ring]
    exact dvd_sub (dvd_mul_right _ _) h3
  refine ⟨x,y,H.1,H.2,by simpa [S] using h1,?_,aux x y h1 hxy,
    aux y x (by linear_combination h1) (by rw [mul_comm,hxy]),?_⟩
  · have e : x^2+x+1=u*(-1) := by linear_combination x*h1-hxy
    have h6 : S x y 6=3*(1+u)^2-2*u^3 := by
      have en : u= -x^2-x-1 := by linear_combination e
      rw [en,S]; unfold y;ring
    rw [h6,hu,sub_self]
  · rw [hxy,show (1+u)^3-1=3*(u+u^2)+u^3 by ring]
    exact dvd_add (dvd_mul_right _ _) h3

