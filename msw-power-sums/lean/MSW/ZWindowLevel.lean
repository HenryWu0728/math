module

public import MSW.ZDoubleDeep

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZWindow
open Window (Digit make_digit)
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T Z : R} {m e : ℤ} {h i t : ℕ} {A B : k}

variable [CharZero R]
theorem digit (hm : Odd m) (he : Odd e) (me : m < e) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (ze : ZS x y e=0) (et : D.Ex (x-D.lf (D.rd x)) t)
    (ey : D.Ex (y-D.lf (D.rd y)) t) (ht : 0<t) (th : t*h=D.e) (ev : Even h)
    (hz : (x^m-D.lf (D.rd x^m))^h=2*Z) :
    Window.Digit D (D.rd x^m) (D.rd y^m) (x^m-D.lf (D.rd x^m)) Z t h := by
  have hh : 2≤h := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (th.symm ▸ D.ep : 0<t*h))
    (even_iff_two_dvd.mp ev)
  obtain ⟨i,hi⟩ := dyadic D hm he me hx hy zm ze et ey ht th hh (.inl ev)
  exact make_digit D (zpow_ne_zero _ hx) (zpow_ne_zero _ hy) (D.zsum zm) (D.zodd_ex hm hx et)
    ht th hi hz (dyadic_eq D hm he me hx hy zm ze et ey ht th rfl hi rfl hz)

end MSW.Place.ZWindow

namespace MSW.Place.ZWindow
open ZDouble
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {L M x y T Z z : R} {A B U V : k} {m e d n : ℤ} {h i t : ℕ}

open Window (Digit two_terms slope_read small1 high_small)
open Double (delta)

omit [PerfectRing k 2] in
theorem small_level (hx : D.rd x≠0) (hy : D.rd y≠0) (zm : ZS x y m=0)
    (dg : Window.Digit D (D.rd x^m) (D.rd y^m) T Z t 2)
    (lv : Level D x y T Z m 0 L M)
    (rs : U+V=1) (e0 : (U*D.rd L+V*D.rd M)^2=1+U*V)
    (e1 : D.Lo (D.lf U * delta D L + D.lf V * delta D M) D.e) :
    U=(D.rd x^m)^4 ∧ (D.rd x^m*D.rd y^m)^2=(1+D.rd x^m*D.rd y^m)^3 := by
  have te : 2*t=D.e := by rw [mul_comm,dg.depth]
  obtain ⟨z,hz⟩ := dg.size.dvd dg.exact.lo
  have aux := two_terms D dg.size dg.pos te.le (a:=1) (b:=1)
    (u:=((D.rd x^m)^2)^2+D.rd x^m) (v:=(D.rd x^m)^2+D.rd x^m)
    (w:=(D.rd x^m*D.rd y^m)^2) (by simpa only [map_one,one_mul] using dg.eq) dg.exact.lo hz
  obtain ⟨l,hl,ll⟩ := slope_read D dg.size dg.pos te (zpow_ne_zero m hx)
    (by simpa using lv.xl) hz
  obtain ⟨r,hr,rr⟩ := slope_read D dg.size dg.pos te (zpow_ne_zero m hy)
    (by simpa using lv.yl) hz
  rw [hl,hr] at e1
  have e' : D.Lo (T*(D.lf U*l+D.lf V*r)) (t+t) := by
    rw [←two_mul,te]; exact e1.as_eq (by ring)
  exact small1 (D.zsum zm) (zpow_ne_zero m hx) (zpow_ne_zero m hy) dg.neq rs lv.left0 lv.right0
    aux.1 (by simpa using aux.2) ll rr e0 (by simpa using (dg.size.cancel e').red dg.pos)

variable [CharZero R]

omit [PerfectRing k 2] in
theorem small_high (hx : D.rd x≠0) (hy : D.rd y≠0) (zm : ZS x y m=0)
    (dg : Window.Digit D (D.rd x^m) (D.rd y^m) T Z t 2)
    (lv : Level D x y T Z m 0 L M) (np : n≠0) (zn : ZS x y (2*n)=0)
    (cc : 1+D.rd x^(2*n)*D.rd y^(2*n)=0) : False := by
  have te : 2*t=D.e := by rw [mul_comm,dg.depth]
  obtain ⟨z,hz⟩ := dg.size.dvd dg.exact.lo
  have aux := two_terms D dg.size dg.pos te.le (a:=1) (b:=1)
    (u:=((D.rd x^m)^2)^2+D.rd x^m) (v:=(D.rd x^m)^2+D.rd x^m)
    (w:=(D.rd x^m*D.rd y^m)^2) (by simpa only [map_one,one_mul] using dg.eq) dg.exact.lo hz
  obtain ⟨cx,cy,_⟩ := D.odd_cube (D.zsum zn) cc
  have pair := ZCyclo.cyclo_pair_at D cx cy (x:=x) (y:=y) (m:=2*n) zn
  rw [← D.lf_zp,← D.lf_zp] at pair
  obtain ⟨a,b,ra,rb,e⟩ := ZCyclo.raw pair np (lv.eval D zn)
  have g := congrArg D.rd e
  simp only [map_mul,map_add,map_pow,rd_lf,map_zero,ra,rb] at g
  refine high_small (D.zsum zm) (zpow_ne_zero m hx) (zpow_ne_zero m hy) dg.neq (D.zsum zn)
    cc lv.left0 lv.right0 aux.1 (w:=D.rd (ZCyclo.digit R n)) ?_ ?_
  · simpa only [mul_comm] using g
  · unfold ZCyclo.digit; split <;> simp

end MSW.Place.ZWindow
