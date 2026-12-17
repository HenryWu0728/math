module

public import CKW.Residue

@[expose] public section

noncomputable section
namespace CKW

def S {R : Type*} [CommRing R] (x y : R) (m : ℕ) : R := 1+x^m+y^m
def G {R : Type*} [CommRing R] (x y : R) : R := -(1+x)*(1+y)*(x+y)
lemma mapG {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A) (x y : R) :
    f (G x y) = G (f x) (f y) := by simp [G]
lemma G_at {R : Type*} [CommRing R] {a b : R} (h : 1+a+b=0) :
    G a b = a*b := by
  have hb : b = -1-a := by linear_combination h
  rw [hb]; unfold G; ring
lemma G_pow {R : Type*} [CommRing R] [CharP R 3] (x y : R) (l : ℕ) :
    G (x^(3^l)) (y^(3^l)) = G x y ^ (3^l) :=
  (mapG (iterateFrobenius R 3 l) x y).symm

namespace Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k)
@[simp] lemma tr_three : D.tr D.e 3 = 0 := D.at_three.lo.vanish
lemma mult_three {x : R} (h : D.tr D.e x = 0) : ∃ b : R, x = 3*b :=
  D.at_three.dvd (D.vanish.mp h)

lemma cube_bridge (x y : R) (l : ℕ) :
    ∃ g : R, 1 + x^(3^l*3) + y^(3^l*3) = (1+x+y)^(3^l*3)+3*g ∧
    D.tr D.e g = (G (D.tr D.e x) (D.tr D.e y))^(3^l) := by
  let a := (1+x+y)^(3^l)
  have h : D.tr D.e (1+x^(3^l)+y^(3^l)-a) = 0 := by
    simp only [a,map_sub,map_add,map_pow,map_one,add_pow_expChar_pow,one_pow,sub_self]
  obtain ⟨b,hb⟩ := D.mult_three h
  have he : 1+x^(3^l)+y^(3^l) = a+3*b := by linear_combination hb
  refine ⟨G (x^(3^l)) (y^(3^l)) + 3*(a^2*b+3*a*b^2+3*b^3),?_,?_⟩
  · rw [pow_mul, pow_mul y, pow_mul (1+x+y), cube_step, he]
    unfold G a; ring
  · rw [map_add,map_mul,D.tr_three,zero_mul,add_zero,mapG,map_pow,map_pow,G_pow]

lemma red_tr {x y : R} (h : D.tr D.e x = D.tr D.e y) : D.rd x = D.rd y := by
  simpa only [map_sub,sub_eq_zero] using (D.same.mp h).red D.ep

lemma red_pow_zero {x y : R} {q : ℕ} (h : 1+x^(3^q)+y^(3^q)=0)
    [CharP k 3] : 1+D.rd x+D.rd y = 0 := by
  have hh := congrArg D.rd h
  have hh' : (1+D.rd x+D.rd y)^(3^q) = 0 := by
    simpa only [map_add,map_one,map_zero,map_pow,add_pow_expChar_pow,one_pow] using hh
  exact eq_zero_of_pow_eq_zero hh'

lemma from_multiple [CharP k 3] {x y : R} (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (l : ℕ) (h : 1+x^(3^l*3)+y^(3^l*3)=0) :
    1+D.rd x+D.rd y = 0 ∧ D.Ex ((1+x+y)^(3^l*3)) D.e ∧
    ∃ g : R, (1+x+y)^(3^l*3)+3*g = 0 ∧
        D.tr D.e g = G (D.tr D.e x) (D.tr D.e y) ^ (3^l) := by
  have h0 := D.red_pow_zero (x:=x) (y:=y) (q:=l+1) (by rw [pow_succ]; exact h)
  obtain ⟨g,he,hg⟩ := D.cube_bridge x y l
  have hg' : D.rd g ≠ 0 := by
    have hr : D.rd g = D.rd (G x y ^ (3^l)) := D.red_tr (by rw [map_pow,mapG];exact hg)
    rw [hr,map_pow,mapG,G_at h0]
    exact pow_ne_zero _ (mul_ne_zero hx hy)
  rw [h] at he
  refine ⟨h0,?_,g,he.symm,hg⟩
  have hneg : (1+x+y)^(3^l*3) = -(3*g) := by linear_combination -he
  rw [hneg]; simpa using (D.at_three.mul (D.at_unit hg')).neg

variable [CharP k 3] [PerfectRing k 3]
lemma lift_sum {a b : k} (h : 1+a+b=0) :
    ∃ p : R, 1 + D.lf a + D.lf b = 3*p ∧
    ∃ z : k, D.tr D.e p = D.C z ∧ z^3 = a*b := by
  obtain ⟨u,hu⟩ := (frobeniusEquiv k 3).surjective a
  obtain ⟨v,hv⟩ := (frobeniusEquiv k 3).surjective b
  rw [frobeniusEquiv_def] at hu hv
  subst a b
  have h' : 1+u+v=0 := by
    apply (frobeniusEquiv k 3).injective
    simpa only [map_add,map_one,map_zero,frobeniusEquiv_def] using h
  have hz : D.tr D.e (1+D.lf u+D.lf v) = 0 := by
    rw [map_add,map_add,map_one]
    change 1+D.C u+D.C v = 0
    simpa only [map_add,map_one,map_zero] using congrArg D.C h'
  obtain ⟨r,hr⟩ := D.mult_three hz
  refine ⟨9*r^3+G (D.lf u) (D.lf v),?_,u*v,?_,(mul_pow u v 3)⟩
  · rw [map_pow,map_pow,cube_step,hr]; unfold G; ring
  · rw [map_add,map_mul,show (9:R) = 3*3 by norm_num,map_mul,D.tr_three, zero_mul, zero_mul,
      zero_add,mapG, ← G_at h',mapG]
    rfl

lemma P_exact {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (h : 1+a+b=0) :
    D.Ex (1+D.lf a+D.lf b) D.e := by
  obtain ⟨p,hp,z,hz,hz3⟩ := D.lift_sum h
  have hred : D.rd p = z := (D.red_tr (y:=D.lf z) hz).trans (D.sec z)
  have zn : z ≠ 0 := by
    intro e; rw [e,zero_pow (by decide : 3 ≠ 0)] at hz3
    exact mul_ne_zero ha hb hz3.symm
  rw [hp]
  simpa using D.at_three.mul (D.at_unit (show D.rd p ≠ 0 by rwa [hred]))
end Place
end CKW
