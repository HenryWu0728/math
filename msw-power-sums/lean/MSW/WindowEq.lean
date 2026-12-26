module

public import MSW.Window

@[expose] public section
noncomputable section
namespace MSW.Place.Window
open Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {x y u v T Z : R} {m e t i h q p : ℕ}

section
variable {B : Type*} [CommRing B] [CharP B 2] {a b : B}

theorem frob_one (s : a+b=1) (i : ℕ) : a^(2^i)+b^(2^i)=1 := by
  rw [← add_pow_expChar_pow,s,one_pow]

theorem wt (s : a+b=1) (T : B) {r : ℕ} (hr : a^r+b^r=1) :
    (a+T)*b^r+(b+T)*a^r=a^r+a+T := by
  have t : (2:B)=0 := CharTwo.two_eq_zero
  linear_combination (a+T)*hr + a^r*s - a*a^r*t

theorem calc_eq (s : a+b=1) {p q : ℕ} (hp : a^p+b^p=1)
    (hq : a^q+b^q=1) (eq : q=p*2) (T Z L M C : B) (tq : T^q=0)
    (lx : L*a^q=Z+(a*T)^p) (ly : M*b^q=Z+(b*T)^p)
    (e : (a+T)*(L+C*L^2)+(b+T)*(M+C*M^2)=0) :
    (a*b)^q*(Z*(a^q+a+T)+T^p*(a*b)^p*(a^p+a+T)) +
      C*Z^2*((a^q)^2+a+T)=0 := by
  have eq1 : (a*b)^q*((a+T)*L+(b+T)*M) =
      Z*(a^q+a+T)+T^p*(a*b)^p*(a^p+a+T) := by
    rw [← wt s T hq,← wt s T hp,mul_pow,mul_pow]
    rw [mul_pow] at lx ly
    simp only [eq,pow_mul] at lx ly ⊢
    linear_combination (a+T)*(b^p)^2*lx + (b+T)*(a^p)^2*ly
  have lx' : L^2*(a^q)^2=Z^2 := by
    rw [← mul_pow,lx,add_sq,show (2:B)=0 from CharTwo.two_eq_zero,
      ← pow_mul,← eq,mul_pow _ T q,tq]; ring
  have ly' : M^2*(b^q)^2=Z^2 := by
    rw [← mul_pow,ly,add_sq,show (2:B)=0 from CharTwo.two_eq_zero,
      ← pow_mul,← eq,mul_pow _ T q,tq]; ring
  have hq2 : a^(q*2)+b^(q*2)=1 := by
    rw [pow_mul,pow_mul,← add_pow_char_of_commute (p:=2) (Commute.all _ _),hq,one_pow]
  have eq2 : ((a*b)^q)^2*((a+T)*L^2+(b+T)*M^2)=Z^2*((a^q)^2+a+T) := by
    rw [← pow_mul a,← wt s T hq2,mul_pow,pow_mul,pow_mul]
    linear_combination (a+T)*(b^q)^2*lx' + (b+T)*(a^q)^2*ly'
  linear_combination ((a*b)^q)^2*e - (a*b)^q*eq1 - C*eq2

end

variable (D : Place R k) [CharP k 2] [PerfectRing k 2]

theorem half_pow (hm : Odd m) (hx : D.rd x ≠ 0)
    (tx : D.tr D.e (x^m-D.lf (D.rd x^m)) = D.tr D.e T)
    (hp : p=2^i) (hq : q=p*2) (eq : T^q=2*Z) :
    ∃ u L, x = D.lf (D.rd x)*u ∧ u^q = 1+2*L ∧
      D.tr D.e L * D.C (D.rd x^m)^q = D.tr D.e Z + (D.C (D.rd x^m)*D.tr D.e T)^p := by
  obtain ⟨z,hz,ex⟩ := parameter D hx
  obtain ⟨L,hL,lx⟩ := coarse D (u:=1+z) (by simp [hz]) hm (D.lf (D.rd x^m))
    (by rw [D.rd_lf]; exact pow_ne_zero _ hx)
    (by rw [map_pow,← mul_pow,← ex,← map_pow]; exact tx) hp hq eq
  exact ⟨_,L,ex,hL,lx⟩

variable [CharZero R]
theorem odd_eq (hm : Odd m) (he : Odd e) (me : m < e) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (ze : S x y e=0) (et : D.Ex (x-D.lf (D.rd x)) t)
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
    unfold a b; rw [← map_add,D.odd_sum zm,map_one]
  have xt : D.tr D.e (x^m)=a+l := by
    rw [map_sub] at tx
    change D.tr D.e (x^m) - a = l at tx
    linear_combination tx
  have yt : D.tr D.e (y^m)=b+l := by
    have h : 1+D.tr D.e (x^m)+D.tr D.e (y^m)=0 := by simpa only [map_add,map_one,map_zero,S] using congrArg (D.tr D.e) zm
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
    unfold S at zm ze
    rw [eg,pow_add,pow_add,xj,yj,fu,fv] at ze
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
      rw [map_pow] at xt yt
      rw [xt,yt] at h
      simpa only [mul_comm] using h
    · unfold l
      rw [← map_pow,eq,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]

end MSW.Place.Window
