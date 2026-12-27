module

public import MSW.ZOddEightDepth

@[expose] public section

/-!
Appendix A, using shifts by 84 rather than 28. For X=x^m, Y=y^m and
J=1/(XY), the triple (JX³,JY³,J) has trace three and product one.
Thus all computations take place in the original discrete valuation ring.
-/
noncomputable section
open scoped MSW.Signed
namespace MSW.Place
open Eight
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]

private theorem zeight_calc {X Y : R} {t r d : ℕ} (te : 2*t=D.e)
    (hX : D.rd X ≠ 0) (hY : D.rd Y ≠ 0)
    (z : S X Y 1=0) (a : D.rd X^7=1) (b : D.rd Y^7=1)
    (dc : (D.rd X*D.rd Y)^2=(1+D.rd X*D.rd Y)^3)
    (hx : D.Lo (X-D.lf (D.rd X)) t) (hy : D.Lo (Y-D.lf (D.rd Y)) t)
    (rp : r ≠ 0) (p : 64*(r:R) ∣ S X Y (1+84*r))
    (q : (32:R) ∣ S X Y (18+84*d)) : False := by
  rw [S,pow_one,pow_one] at z
  obtain ⟨J,hJ⟩ := isUnit_iff_dvd_one.mp (((D.un _).mp hX).mul ((D.un _).mp hY))
  obtain ⟨Z,g,rz⟩ := scaled_cubic D z hJ.symm dc
  obtain ⟨u,v,w⟩ := root_depth D te hJ.symm a b hx hy
  obtain ⟨l,e⟩ := even_prod d (R:=R)
  have even := trace_even u v w e (scaled_even J d q)
  have odd := trace_odd D u v w g rp (scaled_odd z hJ.symm r p)
  exact obstruction D g rz d r (quadratic D g rz e even) odd

theorem zodd_eight {m e d : ℤ} {t : ℕ} (hm : Odd m) (_he : Odd e) (hd : Odd d)
    (me : m < e) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (ze : ZS x y e=0) (zn : ZS x y (2*d)=0)
    (eq : D.rd x^e = D.rd x^m) (rx : D.rd x^(2*d)=(D.rd x^m)^4)
    (gp : 4 ∣ e-m) (_ht : 0<t) (et : D.Ex (x^m-D.lf (D.rd x^m)) t)
    (te : 2*t=D.e) (dc : (D.rd x^m*D.rd y^m)^2=(1+D.rd x^m*D.rd y^m)^3) : False := by
  have sm := D.zsum zm
  have se := D.zsum ze
  have sn := D.zsum zn
  have eq' : D.rd y^e=D.rd y^m := by rw [eq] at se; exact add_left_cancel (se.trans sm.symm)
  have ry : D.rd y^(2*d)=(D.rd y^m)^4 := by rw [rx] at sn; grind
  obtain ⟨a,b⟩ := odd_seven sm dc
  have tx : D.Lo (x^m-D.lf (D.rd (x^m))) t := by rw [D.rd_zp]; exact et.lo
  have ty := other_depth D te zm tx
  obtain ⟨u,eu,hu⟩ := ZEight.principal_fourth D te hm hx tx
  obtain ⟨v,ev,hv⟩ := ZEight.principal_fourth D te hm hy ty
  obtain ⟨g,i,r,l,s,w,gp,hi,ri,re,le⟩ := ZEight.indices hm hd me gp
  have ro : 0<r := by rw [ri]; exact Nat.mul_pos gp (Odd.pos hi)
  have first (z : k) (h : (z^m)^7=1) (f : z^e=z^m) : z^(m*↑(1+84*r:ℕ))=z^e := by
    rw [zpow_mul,zpow_natCast,pow_add,pow_one,show 84*r=7*(12*r) by ring,pow_mul,h,one_pow,mul_one,f]
  have second (z : k) (h : (z^m)^7=1) (f : z^(2*d)=(z^m)^4) : z^(m*↑(18+84*l:ℕ))=z^(2*d) := by
    rw [zpow_mul,zpow_natCast,show 18+84*l=4+7*(2+12*l) by omega,pow_add,pow_mul,h,one_pow,mul_one,f]
  have p := ZEight.transfer D hx hy eu ev hu hv s g re (first _ a eq) (first _ b eq') ze
  have q := ZEight.transfer D hx hy eu ev hu hv w 1
    (by rw [Nat.cast_one,mul_one]; exact le) (second _ a rx) (second _ b ry) zn
  have div : 64*(r:R) ∣ 256*(g:R) := by
    rw [ri,Nat.cast_mul,←mul_assoc]
    have un : IsUnit (i:R) := (D.un _).mp (by rw [map_natCast,odd_cast_one hi]; exact one_ne_zero)
    obtain ⟨v,ev⟩ := (show (i:R) ∣ 4 from un.dvd)
    exact ⟨v,by linear_combination 64*(g:R)*ev⟩
  have f : (32:R) ∣ 256*(↑(1:ℕ):R) := ⟨8,by norm_num⟩
  refine D.zeight_calc (X:=x^m) (Y:=y^m) (d:=l) te
    (by rw [D.rd_zp]; exact zpow_ne_zero _ hx) (by rw [D.rd_zp]; exact zpow_ne_zero _ hy)
    (by simpa [ZS,S] using zm) (by rw [D.rd_zp,a]) (by rw [D.rd_zp,b])
    (by rw [D.rd_zp,D.rd_zp]; exact dc) tx ty ro.ne' ?_ ?_
  · simpa only [ZS,S,zp_mul_nat] using div.trans p
  · simpa only [ZS,S,zp_mul_nat] using f.trans q

end MSW.Place
