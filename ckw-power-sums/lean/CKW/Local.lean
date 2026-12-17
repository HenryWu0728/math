module

public import CKW.Lift

@[expose] public section

noncomputable section
namespace CKW
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {x y : R} {m d j l t : ℕ}
variable [CharP k 3] [PerfectRing k 3]


def Separated (a b s : ℕ) : Prop :=
  ∀ q i j : ℕ, a=i*3^q → b=j*3^q → ¬3 ∣ i → ¬3 ∣ j →
    ∀ n : ℕ, j ≡ i [MOD 3^n] → n ≤ s

lemma Separated.symm {a b s : ℕ} (h : Separated a b s) : Separated b a s :=
  fun q i j hi hj h1 h2 n e ↦ h q j i hj hi h2 h1 n e.symm

lemma separated_large {a b s : ℕ} (h : a ≠ b) (ha : a ≤ s) (hb : b ≤ s) : Separated a b s := by
  intro q i j hi hj _ _ n e
  have hi' : i ≤ a := hi ▸ Nat.le_mul_of_pos_right i (by positivity)
  have hj' : j ≤ b := hj ▸ Nat.le_mul_of_pos_right j (by positivity)
  by_contra! hn
  have hl : n < 3^n := Nat.lt_pow_self (by decide)
  have := e.eq_of_lt_of_lt (by omega) (by omega)
  subst j;exact h (hi.trans hj.symm)

namespace Base
variable (B : Base D x y m)
include B

omit [CharP k 3] [PerfectRing k 3] in
theorem near {s : ℕ} (hj : ¬3 ∣ j) (hne : j ≠ m)
    (hs : ∀ n, j ≡ m [MOD 3^n] → n ≤ s) (hz : D.Lo (S x y j) (D.prec s)) :
    ∃ f : B.chart.Probe, D.Lo f.val (D.prec f.s) ∧ j ≡ m*f.N [MOD 3] := by
  have h : 1+D.rd x ^ j+D.rd y ^ j=0 := by
    simpa only [S,map_add,map_pow,map_zero,map_one] using hz.red (by have := D.deeper s;omega)
  obtain ⟨f,hx,hy,_,_,eq,hm⟩ := B.test hj hne h
  refine ⟨f,?_,eq⟩
  rw [Chart.Probe.val,hx,hy]
  exact hz.down (max_le (D.cut_bound s) (D.pair_bound (hs _ hm)))

theorem not_constant (ht : D.Ex B.chart.T t) (he : D.e=t*3^(l+1))
    {Y : R} (hY : D.tr (D.e+D.cut) Y = D.tr (D.e+D.cut) (y^(3^(l+1))))
    {v : R} {z : k} (hv : 1+(x^(3^(l+1)))^m+Y^m=3*v)
    (hz : D.tr D.cut v=(D.co D.cut_le) z) : False := by
  obtain ⟨w,hw,hw'⟩ := D.cube_bridge (x^m) (y^m) l
  have hz0 := B.hz
  unfold S at hz0
  rw [hz0,zero_pow (by positivity),zero_add,← pow_succ,pow_right_comm x,pow_right_comm y] at hw
  have hgw : D.tr D.cut v=D.tr D.cut w := by
    apply D.same.mpr
    apply D.at_three.cancel
    rw [mul_sub,← hv,← hw]
    apply D.same.mp
    simp only [map_add,map_pow (D.tr _) Y,hY, map_pow (D.tr _) (y^(3^(l+1)))]
  have hgg : D.tr D.e w=D.tr D.e (G (x^m) (y^m) ^ (3^l)) := by rw [map_pow,mapG];exact hw'
  have eq := hz.symm.trans (hgw.trans (((D.same.mp hgg).down D.cut_le).eq))
  rw [map_pow,mapG] at eq
  have := D.third_char (by unfold Place.cut;omega) D.cut_le
  have hs : 1+D.tr D.cut (x^m)+D.tr D.cut (y^m)=0 := by
    simpa only [map_add,map_one,map_zero] using congrArg (D.tr D.cut) hz0
  have h1 : D.tr D.cut (x^m)=(D.co D.cut_le) B.chart.A + D.tr D.cut B.chart.T := by
    rw [D.split_exact x m,map_add];rfl
  have h2 : D.tr D.cut (y^m)=(D.co D.cut_le) B.chart.B - D.tr D.cut B.chart.T := by
    rw [h1] at hs
    have h := congrArg (D.co D.cut_le) B.chart.h
    rw [map_add,map_add,map_one,map_zero] at h
    linear_combination hs-h
  rw [G_at hs,h1,h2,show ((D.co D.cut_le) B.chart.A+D.tr D.cut B.chart.T)*((D.co D.cut_le) B.chart.B-D.tr D.cut B.chart.T)=
    (D.co D.cut_le) (B.chart.A*B.chart.B) + D.tr D.cut B.chart.T * (D.co D.cut_le) (B.chart.B-B.chart.A) +
      D.tr D.cut B.chart.T^2*(D.co D.cut_le) (-1) by rw [map_mul,map_sub,map_neg,map_one];ring,
    add_pow_expChar_pow,add_pow_expChar_pow,mul_pow,mul_pow,
    pow_right_comm _ 2] at eq
  have tp := ht.le B.chart.small
  have t0 : 0 < t*3^l := by positivity
  have hlt : 2*(t*3^l) < D.cut := by unfold Place.cut;rw [he,pow_succ,← mul_assoc t];omega
  apply pow_ne_zero (3^l) (show (-1:k) ≠ 0 by simp)
  apply (Place.coeff2 D.cut_le (ht.pow _) t0 hlt
    (a:=(B.chart.A*B.chart.B)^(3^l)-z) (b:=(B.chart.B-B.chart.A)^(3^l)) ?_).2.2
  rw [map_sub,map_pow (D.co D.cut_le),map_pow (D.co D.cut_le),map_pow (D.co D.cut_le),map_pow (D.tr _)]
  linear_combination -eq
theorem two {u s : ℕ} (hd : ¬3 ∣ d) (hj : ¬3 ∣ j) (hne : j*3^(u+1) ≠ d*3^(l+1))
    (sep : Separated (d*3^(l+1)) (j*3^(u+1)) s)
    (adj : ∃ Y, Base D (x^(3^(l+1))) Y d ∧ D.tr (D.prec s) Y = D.tr (D.prec s) (y^(3^(l+1))))
    (hz : D.Lo (S x y (d*3^(l+1))) (D.prec s))
    (hz' : D.Lo (S x y (j*3^(u+1))) (D.prec s)) : False := by
  obtain ⟨hne',f,t,M,hx,_,ha,_,hf⟩ := B.multiple hd (hz.down (D.cut_bound _))
  obtain ⟨_,g,v,N,_,_,_,_,hg⟩ := B.multiple hj (hz'.down (D.cut_bound _))
  rcases lt_trichotomy l u with h|h|h
  · exact M.diff_index N h
  · subst u
    obtain ⟨ht,ho⟩ := M.align N
    have hfg := Nat.eq_of_mul_eq_mul_right (show 0 < 3^(l+1) by positivity) ho
    obtain ⟨Y,C,hY⟩ := adj
    have hy' : D.Lo (S (x^(3^(l+1))) Y j) (D.prec s) := by
      rw [S,mul_comm,pow_mul,pow_mul] at hz'
      apply D.vanish.mp
      rw [S,map_add,map_pow (D.tr _) Y,hY,← map_pow,← map_add]
      exact hz'.vanish
    obtain ⟨w,hw,hw'⟩ := C.near hj (fun e ↦ hne (by rw [e]))
      (sep _ _ _ rfl rfl hd hj) hy'
    have hY' := ((D.same.mp hY).down (D.cut_bound s)).eq
    have hw0 := hw.down (D.pair_bound (s:=w.s) le_rfl)
    have he : D.e=t*3^(l+1)*f.order := by rw [M.he,Nat.mul_right_comm]
    have hp := f.ord_pos
    rcases lt_trichotomy f.order 2 with h|h|h
    · rw [show f.order=1 by omega,mul_one] at he
      have hc : D.Lo C.chart.T D.e := by
        apply D.vanish.mp
        rw [lifted M C hx ha le_rfl D.ep (by rw [he];nlinarith)]
        exact (((M.ht.lo.pow _).down he.le).right _).vanish
      have hr : 1+D.rd (x^(3^(l+1)))^m+D.rd Y^m=0 := by
        have hy : D.rd Y=D.rd (y^(3^(l+1))) := by
          simpa [sub_eq_zero] using (D.same.mp hY).red (by have := D.deeper s;omega)
        rw [hy]
        rw [map_pow,map_pow,pow_right_comm (D.rd x),pow_right_comm (D.rd y)]
        simpa only [chart,map_add,map_one,map_zero,iterateFrobenius_def] using
          congrArg (iterateFrobenius k 3 (l+1)) B.chart.h
      obtain ⟨p,hx',hy',_⟩ := C.test B.hm (Ne.symm hne') hr
      obtain ⟨z,v,hv,hzv⟩ := w.constants p hw hc
      rw [Chart.Probe.val,hx',hy'] at hv
      exact B.not_constant M.ht he hY' hv hzv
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
      exact w.half hw0 (ex_lift M C hx ha (by omega)) he hs (half_lift M C hx ha h)
    · exact w.zero_big hw0 (ex_lift M C hx ha (by omega)) he h f.shape
  · exact N.diff_index M h

theorem close_near {s b c : ℕ} (bp : 0 < b) (cp : 0 < c) (hb : 3 ∣ b)
    (hcm : c ≠ m) (hcb : c ≠ b) (sep : Separated b c s) (sep' : Separated m c s)
    (adj : ∀ l d, b=d*3^(l+1) → ¬3 ∣ d →
      ∃ Y, Base D (x^(3^(l+1))) Y d ∧ D.tr (D.prec s) Y = D.tr (D.prec s) (y^(3^(l+1))))
    (zb : D.Lo (S x y b) (D.prec s)) (zc : D.Lo (S x y c) (D.prec s)) : False := by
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
        exact B.two hd hj hcb sep (adj _ _ rfl hd) zb zc
    obtain ⟨f,hf,_⟩ := B.near hc hcm (sep' 0 m c (by simp) (by simp) B.hm hc) zc
    obtain ⟨_,g,t,hg,_⟩ := B.multiple hd (zb.down (D.cut_bound _))
    exact f.one hg (hf.down (D.pair_bound le_rfl))

theorem close {b c : ℕ} (bp : 0 < b) (cp : 0 < c) (hb : 3 ∣ b)
    (hcm : c ≠ m) (hcb : c ≠ b) (zb : S x y b=0) (zc : S x y c=0) : False := by
  apply B.close_near (s:=m+b+c) bp cp hb hcm hcb
    (separated_large hcb.symm (by omega) (by omega))
    (separated_large hcm.symm (by omega) (by omega))
  · intro l d he hd
    subst b
    exact ⟨_,B.power hd zb,rfl⟩
  · rw [zb];exact D.lzero _
  · rw [zc];exact D.lzero _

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
