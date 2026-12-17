module

public import CKW.MainTerm
public import CKW.Break

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical

def jump (i : ℕ) := if p.A^(3^i) = p.A then 3^i+1 else 3^i

omit [CharP k 3] [PerfectRing k 3] in
theorem jump_bound (i : ℕ) : 3^i ≤ p.jump i ∧ p.jump i ≤ 3^i+1 := by
  unfold jump; split <;> omega

omit [CharP k 3] [PerfectRing k 3] in
@[simp] theorem jump_zero : p.jump 0 = 2 := by simp [jump]

omit [CharP k 3] [PerfectRing k 3] in
theorem inv_sum : p.A⁻¹ + p.B⁻¹ = -(p.A*p.B)⁻¹ := by
  have := p.ha; have := p.hb
  field_simp
  linear_combination p.h

theorem high_ex (ht : D.Ex p.T t) (he : 2*t ≤ D.e)
    (hi : 0 < i) (his : i ≤ s) (hb : ¬3 ∣ b) :
    D.Ex (p.term s b i) (D.e*(s-i)+t*p.jump i) := by
  have tp := ht.le p.small
  have hn : t+1 ≤ D.e := by omega
  have hq : 3 ≤ 3^i := Nat.pow_le_pow_right (n:=3) (by decide) hi
  obtain ⟨v,hv,hl⟩ := p.slope ht (by omega)
  obtain ⟨u,hu,hr⟩ := p.higher hv hl ht.lo he hi his b
  let c := (b:k) * (p.A*p.B)⁻¹^(3^i)
  have hc : c ≠ 0 := mul_ne_zero (mt (CharP.cast_eq_zero_iff k 3 b).mp hb)
    (pow_ne_zero _ (inv_ne_zero (mul_ne_zero p.ha p.hb)))
  let w := p.A^(3^i)-p.A
  have eq : D.tr (t+1) u = D.tr (t+1) (D.lf c*(D.lf w-p.T)) := by
    rw [hr hn (by nlinarith),map_mul,map_sub (D.tr _),D.to_co hn,D.to_co hn]
    unfold c w; rw [map_mul,map_natCast]
  have ex := D.at_unit (show D.rd (D.lf c) ≠ 0 by simpa)
  have pre := (D.at_three.pow (s-i)).mul (ht.pow (3^i))
  rw [hu,jump]; split
  next h =>
    rw [show w = 0 by exact sub_eq_zero.mpr h,map_zero,zero_sub] at eq
    have H := pre.mul ((ex.mul ht.neg).of_tr eq.symm (by omega))
    simpa only [zero_add,Nat.mul_add,mul_one,add_assoc] using H
  next h =>
    have h0 := D.at_unit (show D.rd (D.lf w) ≠ 0 by simpa [w,sub_eq_zero])
    rw [sub_eq_add_neg] at eq
    have H := pre.mul ((ex.mul (h0.plus ht.lo.neg tp)).of_tr eq.symm (by omega))
    simpa using H

theorem first_ex (ht : D.Ex p.T t) (he : 2*t < D.e)
    (hs : 0 < s) (hb : ¬3 ∣ b) :
    D.Ex (p.term s b 0) (D.e*s+t*2) := by
  obtain ⟨v,hv,hl⟩ := p.slope ht (by omega)
  have hvm : D.rd v = -1 := by
    have h := hl.red (by omega)
    rw [map_add,map_one] at h
    linear_combination h
  obtain ⟨a,c,h,ha,hc⟩ := p.term0_form b hs
  have hunit : D.rd (a+v^2*c) ≠ 0 := by
    rw [map_add,map_mul,map_pow,hvm,ha,hc,
      show 2*(b:k)*p.A⁻¹+(-1)^2*(2*b*p.B⁻¹) = 2*b*(p.A⁻¹+p.B⁻¹) by ring,p.inv_sum]
    exact mul_ne_zero (mul_ne_zero (by exact mt (CharP.cast_eq_zero_iff k 3 2).mp (by decide))
      (mt (CharP.cast_eq_zero_iff k 3 b).mp hb)) (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero p.ha p.hb)))
  have H := ((ht.pow 2).mul (D.at_unit hunit)).plus (p.p_ex.lo.left (-(b:R))) (by omega)
  rw [h,hv,show -(b:R)*p.P+p.T^2*a+(p.T*v)^2*c = p.T^2*(a+v^2*c)+(-(b:R))*p.P by ring]
  exact (D.at_three.pow s).mul H

theorem term_exact (ht : D.Ex p.T t) (he : 2*t < D.e)
    (hs : 0 < s) (hb : ¬3 ∣ b) (hi : i ≤ s) :
    D.Ex (p.term s b i) (D.e*(s-i)+t*p.jump i) := by
  by_cases h : i = 0
  · subst i; rw [jump_zero,Nat.sub_zero]; exact p.first_ex ht he hs hb
  exact p.high_ex ht he.le (by omega) hi hb
