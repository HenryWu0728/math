module

public import MSW.ZOddHighDigit

@[expose] public section

/-! Realize the Frobenius interchange at any prescribed finite precision. -/
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] (D : Place R k)
  [CharP k 2] [PerfectRing k 2]
variable {u v : R} {a b e d r s : k} {m j n : ℤ}

def ZPwr (A B u v : R) (m : ℤ) := 1+A*u^m+B*v^m

private theorem zswitch_at {u' v' : R} (q : ℕ)
    (ru : D.rd u=1) (rv : D.rd v=1) (pos : 0<D.e*q)
    (hu : D.Lo (u-u') (D.e*q)) (hv : D.Lo (v-v') (D.e*q))
    {U V : R} (tu : D.Teich 6 u' U) (tv : D.Teich 6 v' V)
    (z : ZPwr (D.lf a) (D.lf b) u v m = 0) :
    (2:R)^q ∣ ZPwr (D.lf (a^64)) (D.lf (b^64)) U V m := by
  have rx := hu.red pos
  have ry := hv.red pos
  rw [map_sub,sub_eq_zero] at rx ry
  obtain ⟨a',ea,_⟩ := D.zodd_secant rx m
  obtain ⟨b',eb,_⟩ := D.zodd_secant ry m
  have h : (2:R)^q ∣ ZPwr (D.lf a) (D.lf b) u' v' m := by
    apply (D.at_two.pow q).dvd
    rw [show ZPwr (D.lf a) (D.lf b) u' v' m =
        -((u-u')*(D.lf a*a')+(v-v')*(D.lf b*b')) by
      unfold ZPwr at *; linear_combination z-D.lf a*ea-D.lf b*eb]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _))
  obtain ⟨i,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · simp only [ZPwr,zp_nat] at h ⊢
    exact ((Teich.one.add ((Teich.lift a).mul (tu.pow i))).add ((Teich.lift b).mul (tv.pow i))).transport h
  have ux : IsUnit u' := (D.un _).mp (by rw [←rx,ru]; exact one_ne_zero)
  have vy : IsUnit v' := (D.un _).mp (by rw [←ry,rv]; exact one_ne_zero)
  have UX : IsUnit U := (D.un _).mp (by rw [tu.res,←rx,ru,one_pow]; exact one_ne_zero)
  have VY : IsUnit V := (D.un _).mp (by rw [tv.res,←ry,rv,one_pow]; exact one_ne_zero)
  have fix {X Y : R} (hX : IsUnit X) (hY : IsUnit Y) (A B : R) :
      (2:R)^q ∣ ZPwr A B X Y (-(i:ℤ)) ↔ (2:R)^q ∣ X^i*Y^i+A*Y^i+B*X^i := by
    rw [← ((hX.pow i).mul (hY.pow i)).dvd_mul_left]
    have cancel {x : R} (hx : IsUnit x) : x^i*x^(-(i:ℤ))=1 := by
      rw [←zp_nat,←zp_add hx,add_neg_cancel]
      exact (zp_nat _ 0).trans (pow_zero _)
    rw [show X^i*Y^i*ZPwr A B X Y (-(i:ℤ))=X^i*Y^i+A*Y^i+B*X^i by
      unfold ZPwr; linear_combination A*Y^i*cancel hX + B*X^i*cancel hY]
  rw [fix ux vy] at h
  rw [fix UX VY]
  exact ((((tu.pow i).mul (tv.pow i)).add ((Teich.lift a).mul (tv.pow i))).add
    ((Teich.lift b).mul (tu.pow i))).transport h

theorem zhigh_switch (hu : D.Unram u) (hv : D.Unram v)
    (ru : D.rd u=1) (rv : D.rd v=1)
    (zm : ZPwr (D.lf a) (D.lf b) u v m = 0)
    (zj : ZPwr (D.lf e) (D.lf d) u v j = 0)
    (zn : ZPwr (D.lf r) (D.lf s) u v n = 0)
    (ae : a^64=e) (ea : e^64=a) (ab : a+b=1) (ed : e+d=1)
    (rs : r+s=1) (cy : 1+r*s=0)
    {p : R} (nz : p ≠ 0) :
    ∃ U V, (2:R) ∣ U-1 ∧ (2:R) ∣ V-1 ∧
      p ∣ ZPwr (D.lf e) (D.lf d) U V m ∧ p ∣ ZPwr (D.lf a) (D.lf b) U V j ∧
      p ∣ ZPwr (D.lf r) (D.lf s) U V n := by
  obtain ⟨l,hp⟩ := D.at_some nz
  let q := l+1
  have pos : 0<D.e*q := Nat.mul_pos D.ep (Nat.succ_pos _)
  have dp : p ∣ (2:R)^q := hp.dvd ((D.at_two.pow q).lo.down (by unfold q; have := D.ep; nlinarith))
  obtain ⟨u',iu,du⟩ := hu.approx (D.e*q)
  obtain ⟨v',iv,dv⟩ := hv.approx (D.e*q)
  obtain ⟨U,tu⟩ := iu.remap 6
  obtain ⟨V,tv⟩ := iv.remap 6
  have two {u u' U : R} (r : D.rd u=1) (d : D.Lo (u-u') (D.e*q)) (t : D.Teich 6 u' U) :
      (2:R) ∣ U-1 := by
    have h := d.red pos
    rw [map_sub,sub_eq_zero,r] at h
    simpa [t.res,←h] using t.right.unram.two
  refine ⟨U,V,two ru du tu,two rv dv tv,?_,?_,?_⟩
  · have st := D.zswitch_at q ru rv pos du dv tu tv zm
    have bd : b^64=d := by
      have f := congrArg (iterateFrobenius k 2 6) ab
      rw [map_add,map_one] at f
      change a^64+b^64=1 at f
      rw [ae] at f
      exact add_left_cancel (f.trans ed.symm)
    rw [ae,bd] at st
    exact dp.trans st
  · have st := D.zswitch_at q ru rv pos du dv tu tv zj
    have db : d^64=b := by
      have f := congrArg (iterateFrobenius k 2 6) ed
      rw [map_add,map_one] at f
      change e^64+d^64=1 at f
      rw [ea] at f
      exact add_left_cancel (f.trans ab.symm)
    rw [ea,db] at st
    exact dp.trans st
  · have st := D.zswitch_at q ru rv pos du dv tu tv zn
    rw [show r^64=r by grind,show s^64=s by grind] at st
    exact dp.trans st

omit [PerfectRing k 2] in
include D in
private theorem zhigh_gap (h : (2:R) ∣ u-1) (t : ℤ) : (4:R)*t ∣ u^(m+2*t)-u^m := by
  obtain ⟨L,e⟩ := h
  have eq : u^2=1+4*H L := by rw [show u=1+2*L by linear_combination e]; unfold H; ring
  obtain ⟨z,w⟩ := D.normalized_zpow (H L) t
  have hu := D.ztwo_unit L
  rw [← show u=1+2*L by linear_combination e] at hu
  rw [zp_add hu,zpow_twice,eq,w]
  exact ⟨u^m*(H L+2*((t:R)-1)*H L^2+8*z),by ring⟩

omit [PerfectRing k 2] in
theorem zhigh_near {x y : R} (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (ex : x=D.lf (D.rd x)*u) (ey : y=D.lf (D.rd y)*v)
    {t : ℤ} (hj : j=m+2*t) (hm : Odd m) (ho : Odd j)
    (zm : ZS x y m=0) (zj : ZS x y j=0) (ne : D.rd x^m ≠ D.rd x^j)
    {U V : R} (hU : (2:R) ∣ U-1) (hV : (2:R) ∣ V-1)
    (w : 4*(t:R) ∣ ZPwr (D.lf (D.rd x^m)) (D.lf (D.rd y^m)) U V j)
    (z : 4*(t:R) ∣ ZPwr (D.lf (D.rd x^j)) (D.lf (D.rd y^j)) U V m) :
    4*(t:R) ∣ U-u ∧ 4*(t:R) ∣ V-v := by
  let X := D.lf (D.rd x)*U
  let Y := D.lf (D.rd y)*V
  have rd {u : R} (h : (2:R) ∣ u-1) : D.rd u=1 := by
    obtain ⟨r,e⟩ := h
    rw [show u=1+2*r by linear_combination e]
    simp [map_ofNat,CharTwo.two_eq_zero]
  have rx : D.rd x=D.rd X := by simp [X,rd hU]
  have ry : D.rd y=D.rd Y := by simp [Y,rd hV]
  have gap (a b : k) : 4*(t:R) ∣ ZPwr (D.lf a) (D.lf b) U V j-ZPwr (D.lf a) (D.lf b) U V m := by
    rw [hj]
    unfold ZPwr
    obtain ⟨q,eq⟩ := D.zhigh_gap (m:=m) hU t
    obtain ⟨r,er⟩ := D.zhigh_gap (m:=m) hV t
    exact ⟨D.lf a*q+D.lf b*r,by linear_combination D.lf a*eq+D.lf b*er⟩
  have wm : 4*(t:R) ∣ ZS X Y m := by
    have h := dvd_sub w (gap (D.rd x^m) (D.rd y^m))
    simpa [ZPwr,ZS,X,Y,zp_mul,D.lf_zp] using h
  have wj : 4*(t:R) ∣ ZS X Y j := by
    have h := dvd_add (gap (D.rd x^j) (D.rd y^j)) z
    simpa [ZPwr,ZS,X,Y,zp_mul,D.lf_zp] using h
  obtain ⟨a,b,c,d,h,g⟩ := D.zodd_solve hm ho rx ry zm zj ne
  have solve {x u U p q : R} (hx : D.rd x ≠ 0) (ex : x=D.lf (D.rd x)*u)
      (h : x-D.lf (D.rd x)*U = p*ZS X Y m+q*ZS X Y j) : 4*(t:R) ∣ U-u := by
    have hv : IsUnit (D.lf (D.rd x)) := (D.un _).mp (by simpa)
    apply hv.dvd_mul_left.mp
    rw [show D.lf (D.rd x)*(U-u) = -(p*ZS X Y m+q*ZS X Y j) by linear_combination ex-h]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right wm _) (dvd_mul_of_dvd_right wj _))
  exact ⟨solve hx ex h,solve hy ey g⟩

end MSW.Place
