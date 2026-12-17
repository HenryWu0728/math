module

public import CKW.Pair

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical
namespace Probe
variable {p} (f : Probe p)

namespace Multiple
variable {f : Probe p} {l j : ℕ} (m : f.Multiple t l)
include m

omit m [CharP k 3] [PerfectRing k 3] in
theorem G_quad_aux {L : Type*} [CommRing L] [CharP L 3] (A B I J X : L)
    (h : 1+A+B=0) (ha : A*I=1) (hb : B*J=1) (hx : X^3=0) :
    G (A-X+I*X^2) (B+X+J*X^2) = A*B+(A-B)*X+X^2 := by
  have h3 : (3:L)=0 := by exact CharP.cast_eq_zero L 3
  have u : (1+(A-X+I*X^2))*(1+(B+X+J*X^2)) = A*B+(A-B)*X := by
    rw [show 1+(A-X+I*X^2) = -B-X+I*X^2 by linear_combination h,
      show 1+(B+X+J*X^2) = -A+X+J*X^2 by linear_combination h]
    linear_combination (I-J+I*J*X)*hx-X^2*ha-X^2*hb-X^2*h3
  unfold G
  rw [neg_mul,u,show A-X+I*X^2+(B+X+J*X^2) = -1+(I+J)*X^2 by linear_combination h]
  linear_combination -(A-B)*(I+J)*hx-B*X^2*ha-A*X^2*hb-X^2*h

theorem quad_formula {Z : R} (ho : f.order=2) (hZ : p.T^(2*3^(l+1))=3*Z)
    {n : ℕ} (hn : n ≤ D.e) (hp : 0 < n) (hn' : n ≤ t*3) :
    let F := D.co hn
    let X := D.tr n p.T
    D.tr n Z = F ((p.A*p.B)^(3^(l+1))) *
      (F (p.A*p.B) + F (p.A-p.B)*X + X^2)^(3^l) := by
  obtain ⟨ha,hs⟩ := f.ord_two ho
  obtain ⟨c,_,hc,h⟩ := m.formula (Z:=Z) (by rwa [ho])
  have hq : 3 ≤ 3^(l+1) := Nat.pow_le_pow_right (n:=3) (by decide) (Nat.succ_pos _)
  have cut : n ≤ D.cut := by
    have eq := m.he
    rw [ho] at eq
    have := Nat.mul_le_mul_left (t*2) hq
    unfold Place.cut;omega
  have e := h hn hp (hn'.trans (Nat.mul_le_mul_left t hq)) cut
  have hh : -c⁻¹^(3^(l+1)) = (p.A*p.B)^(3^(l+1)) := by
    rw [hc ho,inv_neg,inv_inv,Odd.neg_pow (by exact (by decide : Odd 3).pow),neg_neg]
  obtain ⟨x,y⟩ := f.quadratic m.ht.lo hn hn' hp hs ha
  have := D.third_char hp hn
  dsimp only
  rw [e,hh,x,y,G_quad_aux,map_mul (D.co hn) p.A p.B,map_sub (D.co hn)]
  · simpa only [map_add,map_one,map_zero] using congrArg (D.co hn) p.h
  · rw [← map_mul,mul_inv_cancel₀ p.ha,map_one]
  · rw [← map_mul,mul_inv_cancel₀ p.hb,map_one]
  · rw [← map_pow]; exact ((m.ht.lo.pow _).down hn').vanish


omit m in
theorem comparison {z : D.Layer (2*t+1)} {a b c u v d : k}
    (hn : 2*t+1 ≤ D.e) (ht : D.Ex p.T t)
    (hz : z = D.co hn a + D.co hn b*D.tr (2*t+1) p.T + D.co hn c*D.tr (2*t+1) p.T^2)
    (h : z*(D.co hn v-D.tr (2*t+1) p.T) + D.co hn d*(D.co hn u-D.tr (2*t+1) p.T)=0) :
    a*v+d*u=0 ∧ b*v-a-d=0 ∧ c*v-b=0 := by
  have tp := ht.le p.small
  have hx : D.tr (2*t+1) p.T ^3=0 := by rw [← map_pow];exact ((ht.lo.pow _).down (by omega)).vanish
  apply Place.coeff2 hn ht tp (by omega)
  rw [hz] at h
  simp only [map_add,map_sub,map_mul]
  linear_combination h+D.co hn c*hx

theorem pair_impossible (ho : f.order=2) {Z : R} (hZ : p.T^(2*3^(l+1))=3*Z)
    (hn : 2*t+1 ≤ D.e)
    (h : let F := D.co hn
         let X := D.tr (2*t+1) p.T
         D.tr (2*t+1) Z*(F (p.A^(3^(l+1+1))-p.A)-X) +
         F ((p.A*p.B)^(2*3^(l+1)))*(F (p.A^(3^(l+1))-p.A)-X)=0) : False := by
  have tp := m.tp
  have hz := m.quad_formula ho hZ hn (by omega) (by omega)
  let d := p.A*p.B
  have hd : d ≠ 0 := mul_ne_zero p.ha p.hb
  have h3 : (3:k)=0 := by exact CharP.cast_eq_zero k 3
  have h2 : (2:k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 2).mp (by decide)
  dsimp only at h hz
  cases l with
  | zero =>
    rw [pow_zero,pow_one] at hz
    have h' : D.tr (2*t+1) Z = D.co hn (d^3*d) + D.co hn (d^3*(p.A-p.B))*D.tr (2*t+1) p.T +
        D.co hn (d^3)*D.tr (2*t+1) p.T^2 := by
      rw [hz,map_mul (D.co hn) (d^3) d,map_mul (D.co hn) (d^3) (p.A-p.B)]
      simp only [d,pow_one];ring
    obtain ⟨_,lin,quad⟩ := comparison hn m.ht h' h
    have e : p.A^9=1 := by
      have e0 := mul_left_cancel₀ (pow_ne_zero 3 hd) (show d^3*(p.A^9-p.A)=d^3*(p.A-p.B)
        from sub_eq_zero.mp quad)
      linear_combination e0-p.h+p.A*h3
    have ha : p.A=1 := iterateFrobenius_inj k 3 2 (by
      simp only [iterateFrobenius_def,one_pow];exact e)
    have hb : p.B=1 := sub_eq_zero.mp (by linear_combination p.h-ha-h3)
    unfold d at lin
    simp only [ha,hb,one_mul,one_pow,sub_self,mul_zero] at lin
    apply h2;linear_combination -lin
  | succ l =>
    let q := 3^(l+1+1)
    let a := d^q*d^(3^(l+1))
    have h' : D.tr (2*t+1) Z = D.co hn a + D.co hn 0*D.tr (2*t+1) p.T +
        D.co hn 0*D.tr (2*t+1) p.T^2 := by
      have hq : 3 ≤ 3^(l+1) := Nat.pow_le_pow_right (n:=3) (by decide) (Nat.succ_pos _)
      have hx : D.tr (2*t+1) p.T^(3^(l+1))=0 := by
        rw [← map_pow];exact ((m.ht.lo.pow _).down (by nlinarith)).vanish
      have := D.third_char (by omega) hn
      rw [hz,add_pow_expChar_pow,add_pow_expChar_pow,mul_pow _ (D.tr _ _),
        pow_right_comm _ 2,hx]
      simp only [a,map_mul (D.co hn) (d^q),map_pow (D.co hn) d,map_zero,zero_mul,
        add_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      rw [map_pow (D.co hn) (p.A*p.B)]
    obtain ⟨con,lin,_⟩ := comparison hn m.ht h' h
    change a*(p.A^(3^(l+1+1+1))-p.A)+d^(2*q)*(p.A^q-p.A)=0 at con
    have e : a= -d^(2*q) := by linear_combination -lin
    rw [e] at con
    have hp : p.A^(3^(l+1+1+1)) = p.A^q := by
      apply mul_left_cancel₀ (pow_ne_zero (2*q) hd)
      linear_combination -con
    have hf : p.A^3 = p.A := by
      apply iterateFrobenius_inj k 3 (l+1+1)
      simp only [iterateFrobenius_def,← pow_mul]
      rw [mul_comm 3];exact hp
    obtain ⟨ha,hb⟩ := p.fixed hf
    unfold a d at e
    simp only [ha,hb,one_mul,one_pow] at e
    apply h2;linear_combination e
