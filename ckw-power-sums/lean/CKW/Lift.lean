module

public import CKW.Base

@[expose] public section

noncomputable section
namespace CKW
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {x y : R} {m d j l t : ℕ}
variable [CharP k 3] [PerfectRing k 3]

namespace Base
variable {B : Base D x y m} {f : B.chart.Probe} (M : f.Multiple t l)
variable (C : Base D (x^(3^(l+1))) (y^(3^(l+1))) d)
variable (hx : f.x=x^d) (ha : f.a=D.rd x ^ d)
include hx ha M

theorem lifted {n : ℕ} (hn : n ≤ D.e) (hp : 0 < n) (hn' : n ≤ t*2*3^(l+1)) :
    D.tr n C.chart.T = D.tr n (B.chart.T^(3^(l+1))*D.lf (f.dx^(3^(l+1)))) := by
  have := D.third_char hp hn
  have e : t*2 ≤ D.e := by have := M.small;omega
  have h : D.tr (t*2) (f.x-D.lf f.a) = D.tr (t*2) (B.chart.T*D.lf f.dx) := by
    rw [map_sub,(f.linear M.ht.lo e le_rfl).1,D.to_co e,add_sub_cancel_left,map_mul];rfl
  have hh := Place.raise_eq hn hp hn' h
  rw [map_sub,sub_pow_expChar_pow,← map_pow (D.tr n),← map_pow (D.tr n),← map_pow (D.tr n),mul_pow B.chart.T,← map_pow D.lf,
    hx,ha,← map_sub] at hh
  change D.tr n ((x^(3^(l+1)))^d-D.lf (D.rd (x^(3^(l+1))) ^ d)) = _
  rw [map_pow D.rd,pow_right_comm x,pow_right_comm (D.rd x)]
  rw [map_pow D.lf f.dx]
  exact hh

theorem ex_lift (ho : 1 < f.order) : D.Ex C.chart.T (t*3^(l+1)) := by
  have h0 : D.e=t*3^(l+1)*f.order := by rw [M.he,Nat.mul_right_comm]
  have tp := M.tp
  have h : t*3^(l+1)+1 ≤ D.e := by
    rw [h0];nlinarith [show 0 < t*3^(l+1) by positivity]
  have hdx : f.dx ≠ 0 := mul_ne_zero (mul_ne_zero f.nn f.ha) (inv_ne_zero B.chart.ha)
  have he := D.at_unit (x:=D.lf (f.dx^(3^(l+1)))) (by rw [D.rd_lf];exact pow_ne_zero _ hdx)
  apply ((M.ht.pow (3^(l+1))).mul he).of_tr (lifted M C hx ha h (by omega)
    (by nlinarith [show 0 < t*3^(l+1) by positivity])).symm
  omega

theorem half_lift (ho : f.order=2) (hA : C.chart.A=1) :
    ∃ w, C.chart.T^2=3*w ∧ D.rd w=1 := by
  have he : D.e=t*3^(l+1)*2 := by rw [M.he,ho,Nat.mul_right_comm]
  obtain ⟨ha',hs⟩ := f.ord_two ho
  have a : B.chart.A=1 := by
    rw [← ha']
    apply iterateFrobenius_inj k 3 (l+1)
    simp only [iterateFrobenius_def,one_pow,ha]
    change D.rd (x^(3^(l+1))) ^ d = 1 at hA
    rw [map_pow,pow_right_comm] at hA;exact hA
  have b := (B.chart.fixed (by rw [a,one_pow])).2
  obtain ⟨Z,hZ⟩ := M.ratio
  rw [ho] at hZ
  have hZ' := M.quad_formula ho hZ D.ep (by decide) (by have := M.tp;omega)
  have rz : D.rd Z = 1 := by
    have hh : D.tr 1 Z = D.tr 1 1 := by
      simpa only [a,b,one_mul,one_pow,sub_self,map_one,map_zero,zero_mul,add_zero,
        B.chart.small.vanish,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using hZ'
    simpa [sub_eq_zero] using (D.same.mp hh).red (by decide)
  have hd : f.dx = -1 := by rw [Chart.Probe.dx,(f.n_res hs).1,ha',a,inv_one,mul_one,mul_one]
  have eq : D.tr D.e C.chart.T = D.tr D.e (-(B.chart.T^(3^(l+1)))) := by
    rw [lifted M C hx ha le_rfl D.ep (by rw [he];nlinarith),hd,Odd.neg_pow ((by decide : Odd 3).pow),
      one_pow,map_mul,D.to_co le_rfl,map_neg,map_one,mul_neg_one,map_neg]
  have ht := ex_lift M C hx ha (by omega)
  obtain ⟨w,hw⟩ := D.at_three.dvd (by rw [he];exact (ht.pow 2).lo)
  have heq : D.Lo (3*(w-Z)) (D.e+1) := by
    have hl : D.Lo (C.chart.T- -B.chart.T^(3^(l+1))) D.e := D.same.mp eq
    have hu := C.chart.small.add ((M.ht.lo.pow (3^(l+1))).neg.down
      (show 1 ≤ t*3^(l+1) by have := M.tp;exact Nat.succ_le_of_lt (by positivity)))
    rw [mul_sub,← hw,← hZ,mul_comm 2,pow_mul,show C.chart.T^2-(B.chart.T^(3^(l+1)))^2=
      (C.chart.T- -B.chart.T^(3^(l+1)))*(C.chart.T+ -B.chart.T^(3^(l+1))) by ring]
    exact hl.mul hu
  have hw' := (D.at_three.cancel heq).red (by decide)
  rw [map_sub,rz,sub_eq_zero] at hw';exact ⟨_,hw,hw'⟩
