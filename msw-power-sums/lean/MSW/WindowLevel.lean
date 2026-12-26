module

public import MSW.WindowSmall
public import MSW.OddEight
public import MSW.BelowCycloDouble

@[expose] public section
noncomputable section
namespace MSW.Place.Window
open Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {L M x y T Z z : R} {A B U V : k} {m e h i t d n : ℕ}

omit [CharP k 2] [PerfectRing k 2] in
theorem slope_read (et : D.Ex T t) (ht : 0<t) (te : 2*t=D.e)
    (a : A≠0) (eq : D.Lo (delta D L * D.lf (A^2) - (delta D Z + D.lf A*T)) D.e)
    (hz : delta D Z=T*z) :
    ∃ l, delta D L=T*l ∧ D.rd l*A^2=D.rd z+A := by
  have h : D.Lo (delta D L * D.lf (A^2)) t := by
    rw [hz] at eq
    exact (eq.down (show t≤D.e by omega)).combine ((et.lo.right z).add (et.lo.left (D.lf A)))
      (by ring) le_rfl le_rfl
  obtain ⟨l,hl⟩ := et.dvd (((D.un _).mp (show D.rd (D.lf (A^2)) ≠ 0 by simpa)).dvd_mul_right.mp h)
  rw [hl,hz] at eq
  have hh : D.Lo (T*(l*D.lf (A^2)-(z+D.lf A))) (t+t) := by
    rw [←two_mul,te]; exact eq.as_eq (by ring)
  exact ⟨l,hl,by simpa [sub_eq_zero] using (et.cancel hh).red ht⟩

omit [PerfectRing k 2] in
theorem small_level (hx : D.rd x≠0) (hy : D.rd y≠0) (zm : S x y m=0)
    (dg : Digit D (D.rd x^m) (D.rd y^m) T Z t 2)
    (lv : Level D x y T Z m 0 L M)
    (rs : U+V=1) (e0 : (U*D.rd L+V*D.rd M)^2=1+U*V)
    (e1 : D.Lo (D.lf U * delta D L + D.lf V * delta D M) D.e) :
    U=(D.rd x^m)^4 ∧ (D.rd x^m*D.rd y^m)^2=(1+D.rd x^m*D.rd y^m)^3 := by
  have te : 2*t=D.e := by rw [mul_comm,dg.depth]
  obtain ⟨z,hz⟩ := dg.size.dvd dg.exact.lo
  have aux := two_terms D dg.size dg.pos te.le (a:=1) (b:=1)
    (u:=((D.rd x^m)^2)^2+D.rd x^m) (v:=(D.rd x^m)^2+D.rd x^m)
    (w:=(D.rd x^m*D.rd y^m)^2) (by simpa only [map_one,one_mul] using dg.eq) dg.exact.lo hz
  obtain ⟨l,hl,ll⟩ := slope_read D dg.size dg.pos te (pow_ne_zero m hx)
    (by simpa using lv.xl) hz
  obtain ⟨r,hr,rr⟩ := slope_read D dg.size dg.pos te (pow_ne_zero m hy)
    (by simpa using lv.yl) hz
  rw [hl,hr] at e1
  have e' : D.Lo (T*(D.lf U*l+D.lf V*r)) (t+t) := by
    rw [←two_mul,te]; exact e1.as_eq (by ring)
  exact small1 (D.odd_sum zm) (pow_ne_zero m hx) (pow_ne_zero m hy) dg.neq rs lv.left0 lv.right0
    aux.1 (by simpa using aux.2) ll rr e0 (by simpa using (dg.size.cancel e').red dg.pos)

variable [CharZero R]

omit [PerfectRing k 2] in
theorem small_high (hx : D.rd x≠0) (hy : D.rd y≠0) (zm : S x y m=0)
    (dg : Digit D (D.rd x^m) (D.rd y^m) T Z t 2)
    (lv : Level D x y T Z m 0 L M) (np : 0<n) (zn : S x y (2*n)=0)
    (cc : 1+D.rd x^(2*n)*D.rd y^(2*n)=0) : False := by
  have te : 2*t=D.e := by rw [mul_comm,dg.depth]
  obtain ⟨z,hz⟩ := dg.size.dvd dg.exact.lo
  have aux := two_terms D dg.size dg.pos te.le (a:=1) (b:=1)
    (u:=((D.rd x^m)^2)^2+D.rd x^m) (v:=(D.rd x^m)^2+D.rd x^m)
    (w:=(D.rd x^m*D.rd y^m)^2) (by simpa only [map_one,one_mul] using dg.eq) dg.exact.lo hz
  obtain ⟨cx,cy,_⟩ := D.odd_cube (D.odd_sum zn) cc
  have pair := Cyclo.cyclo_pair_at D cx cy (x:=x) (y:=y) (m:=2*n) zn
  rw [← map_pow D.lf,← map_pow D.lf] at pair
  obtain ⟨a,b,ra,rb,e⟩ := Cyclo.raw pair np (lv.eval D zn)
  have g := congrArg D.rd e
  simp only [map_mul,map_add,map_pow,rd_lf,map_zero,ra,rb] at g
  refine high_small (D.odd_sum zm) (pow_ne_zero m hx) (pow_ne_zero m hy) dg.neq (D.odd_sum zn)
    cc lv.left0 lv.right0 aux.1 (w:=D.rd (Cyclo.digit R n)) ?_ ?_
  · simpa only [mul_comm] using g
  · unfold Cyclo.digit; split <;> simp

omit [CharZero R] [PerfectRing k 2] in
theorem compare_high (dg : Digit D A B T Z t h) (ab : A+B=1) (a : A≠0) (b : B≠0)
    (_hh : Even h)
    (g : D.Lo (Z*D.lf (A^h+A^2) - D.lf ((A*B)^h)*(D.lf (1+A*B)+T)) (2*t)) :
    False := by
  have hp := dg.pos
  obtain ⟨i,hi⟩ := dg.order
  have te : 2*t≤D.e := by
    rw [← dg.depth,mul_comm]
    exact Nat.mul_le_mul_left _ (by rw [hi]; have : 0<2^i := (by positivity); omega)
  obtain ⟨z,hz⟩ := dg.size.dvd dg.exact.lo
  have d := two_terms D dg.size hp te (a:=1) (b:=1) (u:=(A^h)^2+A) (v:=A^h+A)
    (w:=(A*B)^h) (by simpa only [map_one,one_mul] using dg.eq) dg.exact.lo hz
  have j := two_terms D dg.size hp te (a:=0) (b:=1) (u:=A^h+A^2) (v:=1+A*B)
    (w:=(A*B)^h) (by simpa using g) dg.exact.lo hz
  simp only [mul_one,mul_zero,add_zero] at d j
  have nz := pow_ne_zero h (mul_ne_zero a b)
  have hh' : 1+A*B+(A^h)^2+A+(A^h+A^2)=0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    have two : (2:k)=0 := CharTwo.two_eq_zero
    linear_combination -j.1 + (A^h+A^2)*d.2 - ((A^h)^2+A)*j.2 +
      (A*B)^h*(A^h+A^2)*two
  have nt := dg.neq
  apply nt
  apply eq_zero_of_pow_eq_zero (n:=h)
  rw [hi,← pow_succ,add_pow_expChar_pow,one_pow,mul_pow]
  have s := frob_one ab (i+1)
  rw [pow_succ,←hi] at s ⊢
  grind

end MSW.Place.Window
