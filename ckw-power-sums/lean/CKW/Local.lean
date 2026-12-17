module

public import CKW.Lift

@[expose] public section

noncomputable section
namespace CKW
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {x y : R} {m d j l t : ℕ}
variable [CharP k 3] [PerfectRing k 3]

namespace Base
variable (B : Base D x y m)
include B

theorem not_constant (ht : D.Ex B.chart.T t) (he : D.e=t*3^(l+1))
    {v : R} {z : k} (hv : 1+(x^(3^(l+1)))^m+(y^(3^(l+1)))^m=3*v)
    (hz : D.tr D.e v=D.C z) : False := by
  obtain ⟨w,hw,hw'⟩ := D.cube_bridge (x^m) (y^m) l
  have hz0 := B.hz
  unfold S at hz0
  rw [hz0,zero_pow (by positivity),zero_add,← pow_succ,pow_right_comm x,pow_right_comm y,hv] at hw
  have eq := hz.symm.trans ((congrArg (D.tr D.e) (mul_left_cancel₀ D.at_three.ne hw)).trans hw')
  have hs : 1+D.tr D.e (x^m)+D.tr D.e (y^m)=0 := by
    simpa only [map_add,map_one,map_zero] using congrArg (D.tr D.e) hz0
  have h1 : D.tr D.e (x^m)=D.C B.chart.A + D.tr D.e B.chart.T := by
    rw [D.split_exact x m,map_add];rfl
  have h2 : D.tr D.e (y^m)=D.C B.chart.B - D.tr D.e B.chart.T := by
    rw [h1] at hs
    have h := congrArg D.C B.chart.h
    rw [map_add,map_add,map_one,map_zero] at h
    linear_combination hs-h
  rw [G_at hs,h1,h2,show (D.C B.chart.A+D.tr D.e B.chart.T)*(D.C B.chart.B-D.tr D.e B.chart.T)=
    D.C (B.chart.A*B.chart.B) + D.tr D.e B.chart.T * D.C (B.chart.B-B.chart.A) +
      D.tr D.e B.chart.T^2*D.C (-1) by rw [map_mul,map_sub,map_neg,map_one];ring,
    add_pow_expChar_pow,add_pow_expChar_pow,mul_pow,mul_pow,
    pow_right_comm _ 2] at eq
  have tp := ht.le B.chart.small
  have t0 : 0 < t*3^l := by positivity
  have hlt : 2*(t*3^l) < D.e := by rw [he,pow_succ,← mul_assoc t];omega
  apply pow_ne_zero (3^l) (show (-1:k) ≠ 0 by simp)
  apply (Place.coeff2 le_rfl (ht.pow _) t0 hlt
    (a:=(B.chart.A*B.chart.B)^(3^l)-z) (b:=(B.chart.B-B.chart.A)^(3^l)) ?_).2.2
  change D.C _ + _ * D.C _ + _ * D.C _ = 0
  rw [map_sub,map_pow D.C,map_pow D.C,map_pow D.C,map_pow (D.tr _)]
  linear_combination -eq

theorem two {u : ℕ} (hd : ¬3 ∣ d) (hj : ¬3 ∣ j) (hne : j*3^(u+1) ≠ d*3^(l+1))
    (hz : S x y (d*3^(l+1))=0) (hz' : S x y (j*3^(u+1))=0) : False := by
  obtain ⟨hne',f,t,M,hx,_,ha,_,hf⟩ := B.multiple hd hz
  obtain ⟨_,g,v,N,_,_,_,_,hg⟩ := B.multiple hj hz'
  rcases lt_trichotomy l u with h|h|h
  · exact M.diff_index N h
  · subst u
    obtain ⟨ht,ho⟩ := M.align N
    have hfg := Nat.eq_of_mul_eq_mul_right (show 0 < 3^(l+1) by positivity) ho
    have C := B.power hd hz
    obtain ⟨w,hw,hw'⟩ := C.second hj (fun e ↦ hne (by rw [e])) (B.power hj hz').hz
    have he : D.e=t*3^(l+1)*f.order := by rw [M.he,Nat.mul_right_comm]
    have hp := f.ord_pos
    rcases lt_trichotomy f.order 2 with h|h|h
    · rw [show f.order=1 by omega,mul_one] at he
      have hc : D.Lo C.chart.T D.e := by
        apply D.vanish.mp
        rw [lifted M C hx ha le_rfl D.ep (by rw [he];nlinarith)]
        exact (((M.ht.lo.pow _).down he.le).right _).vanish
      have hr : 1+D.rd (x^(3^(l+1)))^m+D.rd (y^(3^(l+1)))^m=0 := by
        rw [map_pow,map_pow,pow_right_comm (D.rd x),pow_right_comm (D.rd y)]
        simpa only [chart,map_add,map_one,map_zero,iterateFrobenius_def] using
          congrArg (iterateFrobenius k 3 (l+1)) B.chart.h
      obtain ⟨p,hx',hy',_⟩ := C.test B.hm (Ne.symm hne') hr
      obtain ⟨z,v,hv,hzv⟩ := w.constants p hw hc
      rw [Chart.Probe.val,hx',hy'] at hv
      exact B.not_constant M.ht he hv hzv
    · have hs : 0 < w.s := by
        by_contra! hs
        obtain ⟨a,ha'⟩ := (f.n_res (f.ord_two h).2).2
        obtain ⟨b,hb'⟩ := (g.n_res (g.ord_two (hfg.symm.trans h)).2).2
        obtain ⟨c,hc'⟩ := (w.n_res (by omega)).2
        rw [ha',mul_add,mul_left_comm m 3] at hf
        rw [hb',mul_add,mul_left_comm m 3] at hg
        rw [hc',mul_add,mul_left_comm d 3] at hw'
        unfold Nat.ModEq at hf hg hw'
        omega
      rw [h] at he
      exact w.half hw (ex_lift M C hx ha (by omega)) he hs (half_lift M C hx ha h)
    · exact w.zero_big hw (ex_lift M C hx ha (by omega)) he h f.shape
  · exact N.diff_index M h

theorem close {b c : ℕ} (bp : 0 < b) (cp : 0 < c) (hb : 3 ∣ b)
    (hcm : c ≠ m) (hcb : c ≠ b) (zb : S x y b=0) (zc : S x y c=0) : False := by
  obtain ⟨v,d,hd,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd bp.ne' 3 (by decide)
  cases v with
  | zero => rw [pow_zero,one_mul] at h; exact hd (h ▸ hb)
  | succ v =>
    rw [mul_comm] at h;subst b
    by_cases hc : 3 ∣ c
    · obtain ⟨u,j,hj,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd cp.ne' 3 (by decide)
      cases u with
      | zero => rw [pow_zero,one_mul] at h;exact hj (h ▸ hc)
      | succ u =>
        rw [mul_comm] at h;subst c
        exact B.two hd hj hcb zb zc
    obtain ⟨f,hf,_⟩ := B.second hc hcm zc
    obtain ⟨_,g,t,hg,_⟩ := B.multiple hd zb
    exact f.one hg hf

end Base

theorem Place.local_zero (D : Place R k) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    {a b c : ℕ} (ap : 0 < a) (ab : a < b) (bc : b < c)
    (hm : ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c)) (ht : 3 ∣ a*b*c)
    (za : S x y a=0) (zb : S x y b=0) (zc : S x y c=0) : False := by
  rw [Nat.prime_three.dvd_mul,Nat.prime_three.dvd_mul] at ht
  by_cases ha : 3 ∣ a
  · by_cases hb : 3 ∣ b
    · exact (Base.mk hx hy (show ¬3 ∣ c by tauto) zc).close ap (by omega) ha
        (by omega) (by omega) za zb
    exact (Base.mk hx hy hb zb).close ap (by omega) ha (by omega) (by omega) za zc
  have B := Base.mk (m:=a) (D:=D) hx hy ha za
  by_cases hb : 3 ∣ b
  · exact B.close (by omega) (by omega) hb (by omega) (by omega) zb zc
  exact B.close (by omega) (by omega) (by tauto) (by omega) (by omega) zc zb
