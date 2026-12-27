module

public import MSW.ZWindow

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZWindow
open Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {x y u v T Z : R} {m e : ℤ} {t i h q p : ℕ}

open Window

variable (D : Place R k) [CharP k 2] [PerfectRing k 2]

theorem half_pow (hm : Odd m) (hx : D.rd x ≠ 0)
    (tx : D.tr D.e (x^m-D.lf (D.rd x^m)) = D.tr D.e T)
    (hp : p=2^i) (hq : q=p*2) (eq : T^q=2*Z) :
    ∃ u L, x = D.lf (D.rd x)*u ∧ u^q = 1+2*L ∧
      D.tr D.e L * D.C (D.rd x^m)^q = D.tr D.e Z + (D.C (D.rd x^m)*D.tr D.e T)^p := by
  obtain ⟨z,hz,ex⟩ := parameter D hx
  obtain ⟨L,hL,lx⟩ := coarse D (u:=1+z) (by simp [hz]) hm (D.lf (D.rd x^m))
    (by rw [D.rd_lf]; exact zpow_ne_zero _ hx)
    (by rw [D.lf_zp,← zp_mul,← ex,← D.lf_zp]; exact tx) hp hq eq
  exact ⟨_,L,ex,hL,lx⟩

variable [CharZero R]
theorem odd_eq (hm : Odd m) (he : Odd e) (me : m < e) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (ze : ZS x y e=0) (et : D.Ex (x-D.lf (D.rd x)) t)
    (ey : D.Ex (y-D.lf (D.rd y)) t) (hp : p=2^i) (hq : q=p*2)
    (lt : t*p < D.e) (eq : T^q=2*Z) (eT : T=x^m-D.lf (D.rd x^m)) :
    let a := D.C (D.rd x^m)
    let b := D.C (D.rd y^m)
    let l := D.tr D.e T
    let z := D.tr D.e Z
    ∃ c : D.Layer D.e, (t*q=D.e → c=1) ∧
      (a*b)^q*(z*(a^q+a+l)+l^p*(a*b)^p*(a^p+a+l)) +
        c*z^2*((a^q)^2+a+l)=0 := by
  intro a b l z
  have hp1 : 0<p := hp ▸ pow_pos (by decide) _
  have tp : t<D.e := (Nat.le_mul_of_pos_right _ hp1).trans_lt lt
  obtain ⟨s,r,hr,eg,gs,rx,ry⟩ := gap D hm he me hx hy zm ze tp et ey
  have si : i+1 ≤ s := by
    by_contra! no
    have hle := Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0<2) (show s ≤ i by omega))
    rw [← hp] at hle
    omega
  let j := 2^(s-(i+1))*r
  have gj : q*j=2^s*r := by
    unfold j
    rw [hq,hp,← pow_succ,← mul_assoc,← pow_add,Nat.add_sub_of_le si]
  rw [← gj] at rx ry eg
  have tx : D.tr D.e (x^m-D.lf (D.rd x^m)) = l := by rw [← eT]
  have ab : a+b=1 := by
    unfold a b; rw [← map_add,D.zsum zm,map_one]
  have xt : D.tr D.e (x^m)=a+l := by
    rw [map_sub] at tx
    change D.tr D.e (x^m) - a = l at tx
    linear_combination tx
  have yt : D.tr D.e (y^m)=b+l := by
    have h : 1+D.tr D.e (x^m)+D.tr D.e (y^m)=0 := by simpa only [map_add,map_one,map_zero,ZS] using congrArg (D.tr D.e) zm
    rw [xt] at h
    grind
  have ty : D.tr D.e (y^m-D.lf (D.rd y^m)) = l := by
    rw [map_sub,yt]; change b+l-b=l; ring
  obtain ⟨u,L,ex,eu,lx⟩ := half_pow D hm hx tx hp hq eq
  obtain ⟨v,M,ey',ev,ly⟩ := half_pow D hm hy ty hp hq eq
  have xj : x^(q*j)=(1+2*L)^j := by
    rw [ex,mul_pow,← map_pow,rx,map_one,one_mul,pow_mul,eu]
  have yj : y^(q*j)=(1+2*M)^j := by
    rw [ey',mul_pow,← map_pow,ry,map_one,one_mul,pow_mul,ev]
  obtain ⟨u',fu⟩ := Cyclo.normalize D L j
  obtain ⟨v',fv⟩ := Cyclo.normalize D M j
  have jp : 0<j := Nat.mul_pos (pow_pos (by decide) _) hr.pos
  have rel : x^m*(L+L^2*((j:R)-1+2*u')) + y^m*(M+M^2*((j:R)-1+2*v')) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne (Nat.cast_ne_zero (R:=R).mpr jp.ne'))
    unfold ZS at zm ze
    rw [eg,zp_add ((D.un _).mp hx),zp_add ((D.un _).mp hy),zp_nat,zp_nat,xj,yj,fu,fv] at ze
    linear_combination ze-zm
  refine ⟨((j:D.Layer D.e)-1),?_,?_⟩
  · intro tq
    have sj : i+1 < s := by
      refine lt_of_le_of_ne si ?_
      intro ee
      rw [← ee,pow_succ,← hp,← hq] at gs
      omega
    obtain ⟨w,hw⟩ : 2 ∣ j := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    rw [hw,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,zero_sub,CharTwo.neg_eq]
  · have gq : q=2^(i+1) := by rw [hq,hp,pow_succ]
    apply calc_eq ab (hp ▸ frob_one ab i) (gq ▸ frob_one ab (i+1)) hq l z
      (D.tr D.e L) (D.tr D.e M) _ _ lx ly
    · have h := congrArg (D.tr D.e) rel
      simp only [map_add,map_mul,map_pow,map_sub,map_natCast,map_one,map_ofNat,map_zero,
        CharTwo.two_eq_zero,zero_mul,add_zero] at h
      rw [xt,yt] at h
      simpa only [mul_comm] using h
    · unfold l
      rw [← map_pow,eq,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]

end MSW.Place.ZWindow
