module

public import CKW.Positive
public import CKW.Eighth

@[expose] public section

noncomputable section
namespace CKW
namespace Sharp
open IsUltrametricDist

lemma endpoint_parameter : ∃ i t : O, i^2= -1 ∧ t^3=3*(i-t) ∧ ‖inc t‖<1 := by
  obtain ⟨i,hi⟩ := sqrt_integral (-1)
  obtain ⟨t,h⟩ := cubic 0 (-3) (3*inc i)
  have he : t^3=3*(inc i-t) := by linear_combination h
  have e := congrArg norm he
  rw [norm_pow,norm_mul,three_norm] at e
  have hlt : ‖t‖ < 1 := by
    by_contra! ht
    have h' := norm_add_le_max (inc i) (-t)
    rw [norm_neg,max_eq_right ((integral _).trans ht),← sub_eq_add_neg] at h'
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤‖t‖^2+‖t‖ by positivity)]
  refine ⟨i,⟨t,hlt.le⟩,hi,?_,hlt⟩
  apply (Valued.integer K₃).subtype_injective
  rw [map_pow,map_mul,map_ofNat,map_sub];exact he

section
variable {R : Type*} [CommRing R]

def point (i t : R) := (1+i)*(1+t)^8

lemma point_calc (i t : R) (hi : i^2= -1) (hn : (9:R)=0)
    (hc : (1+t)^3=1+3*i) :
    point i t ^ 3 = 4-i ∧ point i t ^ 8 = 16*(1+t) ∧ point i t ^ 33 = 4+i := by
  have h1 : (1+3*i)^3 = 1 := by linear_combination (i+3*i^2+3*i^3)*hn
  have h2 : (1+3*i)^8=1-3*i := by
    rw [show 8=3*2+2 by decide,pow_add,pow_mul,h1];linear_combination (i+i^2)*hn
  have hi3 : (1+i)^3=2*(i-1) := by linear_combination (i+3)*hi
  have hi4 : (1+i)^4= -4 := by linear_combination (i^2+4*i+5)*hi
  have hi8 : (1+i)^8=16 := by rw [show 8=4*2 by decide,pow_mul,hi4];ring
  have h3 : point i t ^3=4-i := by
    rw [point,mul_pow,hi3,pow_right_comm (1+t),hc,h2]
    linear_combination -6*hi+i*hn
  refine ⟨h3,?_,?_⟩
  · rw [point,mul_pow,hi8,← pow_mul,show 8*8=3*3*7+1 by decide,
      pow_succ (1+t),pow_mul,pow_mul,hc,h1];ring
  · have a : (4-i)^2=6+i := by linear_combination hi+(1-i)*hn
    have b : (4-i)^3=7+7*i := by
      rw [pow_succ,a];linear_combination -hi+(2-i)*hn
    have d : (4-i)^8=1+3*i := by
      rw [show 8=2*2*2 by decide,pow_mul,pow_mul,a,
        show (6+i)^2= -1+3*i by linear_combination hi+(4+i)*hn]
      linear_combination (i^2-i)*hn
    rw [show 33=3*11 by decide,pow_mul,h3,show 11=8+3 by decide,pow_add,d,b]
    linear_combination 21*hi+(3*i-2)*hn

lemma endpoint_calc (i t : R) (hi : i^2= -1) (ht : t^3=3*(i-t))
    (hn : (9:R)=0) (hu : 3*t^2=0) :
    S (point i t) (point (-i) (3-t)) 3=0 ∧
    S (point i t) (point (-i) (3-t)) 8=0 ∧
    S (point i t) (point (-i) (3-t)) 33=0 := by
  obtain ⟨a,b,c⟩ := point_calc i t hi hn (by linear_combination ht+hu)
  obtain ⟨d,e,f⟩ := point_calc (-i) (3-t) (by rw [neg_sq,hi]) hn
    (by linear_combination -ht+(7-5*t)*hn+4*hu)
  simp only [S,a,b,c,d,e,f]
  exact ⟨by linear_combination hn,by linear_combination 9*hn,by linear_combination hn⟩
end


lemma unit_point (i t : O) (hi : i^2= -1) (ht : ‖inc t‖<1) : ‖inc (point i t)‖=1 := by
  have e : (1+i)*(1-i)=2 := by linear_combination -hi
  have h := (mul_unit (x:=1+i) (y:=1-i) (by rw [e,map_ofNat,norm_two])).1
  rw [point,map_mul,map_pow,norm_mul,norm_pow,h,one_small ht,one_pow,one_mul]

lemma endpoint_bound {i t : O} (ht : t^3=3*(i-t)) (x : O)
    (hx : x ∈ Ideal.span ({9,3*t^2} : Set O)) :
    ‖inc x‖^3 ≤ ‖(3:K₃)‖^5 := by
  have h := div_bound (x:=3) (y:=t^3) ⟨_,ht⟩
  rw [map_pow,norm_pow,map_ofNat] at h
  obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp hx
  rw [← e,map_add]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le_max _ _) 3)
  rw [max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _),max_le_iff]
  constructor
  · have H := div_bound (x:=9) (dvd_mul_left (9:O) a)
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) H 3)
    rw [show (9:O)=(3:O)^2 by norm_num,map_pow,norm_pow,map_ofNat,three_norm];norm_num
  · have H := div_bound (dvd_mul_left (3*t^2) b)
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) H 3)
    rw [map_mul,map_ofNat,map_pow,norm_mul,norm_pow,mul_pow,pow_right_comm ‖inc t‖ 2 3,
      show 5=3+2 by decide,pow_add ‖(3:K₃)‖ 3 2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)

/-- Use the finite-power representatives to prescribe the branches of the
    eighth roots. Their cubes are unchanged in the quotient by (9, 3t²). -/
lemma zero_example : ∃ x y : K₃, ‖x‖=1 ∧ ‖y‖=1 ∧ S x y 8=0 ∧
    ∀ j ∈ ({3,8,33} : Set ℕ), ‖S x y j‖^3 ≤ ‖(3:K₃)‖^5 := by
  obtain ⟨i,t,hi,ht,hl⟩ := endpoint_parameter
  have hl' : ‖inc (3-t)‖<1 := by
    rw [sub_eq_add_neg,map_add,map_neg,map_ofNat]
    apply lt_of_le_of_lt (norm_add_le_max _ _)
    rw [norm_neg,three_norm]
    exact max_lt (by norm_num) hl
  let J : Ideal O := Ideal.span {9,3*t^2}
  let F := Ideal.Quotient.mk J
  have hn : (9:O ⧸ J)=0 := by
    rw [← map_ofNat F 9]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hu : F (3*t^2)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_mul,map_ofNat,map_pow] at hu
  have fi : (F i)^2= -1 := by rw [← map_pow,hi,map_neg,map_one]
  have ft : (F t)^3=3*(F i-F t) := by
    simpa only [map_pow,map_mul,map_ofNat,map_sub] using congrArg F ht
  have div (z : O) (hz : F z=0) : (3:O) ∣ z := by
    obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz :
      z ∈ Ideal.span ({9,3*t^2} : Set O))
    rw [← h]
    exact ⟨3*a+b*t^2,by ring⟩
  let p := point i t
  let q := point (-i) (3-t)
  have ep := endpoint_calc (F i) (F t) fi ft hn hu
  have pe : F (p^8-16*(1+t))=0 := by
    have e := (point_calc (F i) (F t) fi hn (by linear_combination ft+hu)).2.1
    simpa only [p,point,map_sub,map_pow,map_mul,map_add,map_one,map_ofNat,sub_eq_zero] using e
  have eq : F (S p q 8)=0 := by
    simpa only [S,p,q,point,map_add,map_one,map_pow,map_mul,map_neg,map_sub,map_ofNat] using ep.2.1
  have dp : (3:O) ∣ 1+t-p^8 := by
    obtain ⟨a,ha⟩ := div _ pe
    exact ⟨-5*(1+t)-a,by linear_combination -ha⟩
  have dq : (3:O) ∣ 1-3-t-q^8 := by
    obtain ⟨a,ha⟩ := div _ eq
    obtain ⟨b,hb⟩ := dp
    unfold S at ha
    exact ⟨-a-b,by linear_combination -ha-hb⟩
  obtain ⟨x,hx,ex,dx⟩ := eighth_near (unit_point i t hi hl) dp
  obtain ⟨y,hy,ey,dy⟩ := eighth_near (unit_point (-i) (3-t) (by rw [neg_sq,hi]) hl') dq
  have ez : S x y 8=0 := by rw [S,ex,ey];ring
  have cube {a b : O} (he : (9:O) ∣ a^3-b^3) : F a^3=F b^3 := by
    obtain ⟨r,hr⟩ := he
    simpa only [map_sub,map_pow,map_mul,map_ofNat,hn,zero_mul,sub_eq_zero] using congrArg F hr
  have cp : F x^3=point (F i) (F t)^3 := by
    simpa only [p,point,map_mul,map_add,map_pow,map_one] using cube dx
  have cq : F y^3=point (-F i) (3-F t)^3 := by
    simpa only [q,point,map_mul,map_add,map_pow,map_one,map_neg,map_sub,map_ofNat] using cube dy
  refine ⟨inc x,inc y,hx,hy,by simpa only [S,map_add,map_one,map_pow,map_zero] using congrArg inc ez,?_⟩
  intro j hj
  have mem : S x y j ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change F (S x y j)=0
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
    rcases hj with rfl|rfl|rfl
    · simpa only [S,map_add,map_one,map_pow,cp,cq] using ep.1
    · rw [ez,map_zero]
    · simp only [S,map_add,map_one,map_pow,show 33=3*11 by decide,pow_mul,cp,cq]
      simpa only [S,show 33=3*11 by decide,pow_mul] using ep.2.2
  simpa only [S,map_add,map_one,map_pow] using endpoint_bound ht _ mem

end Sharp
end CKW
