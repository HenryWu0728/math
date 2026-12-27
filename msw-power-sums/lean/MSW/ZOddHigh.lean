module

public import MSW.ZOddHighCompare
public import MSW.ZOddDigits

@[expose] public section

/-! Exclusion of a high cyclotomic even zero when the two odd equations
are transverse. This is Appendix B with signed indices. -/
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] (D : Place R k)
  [CharP k 2]

private theorem zbinary_cast (i : ℤ) : (i:k) = 0 ∨ (i:k) = 1 := by
  rcases Int.even_or_odd i with ⟨j,rfl⟩|o
  · left; rw [Int.cast_add,CharTwo.add_self_eq_zero]
  right
  exact zodd_cast_one o

omit [CharP k 2] in
/-- Recover nonnegative exponents for the finite-field dichotomy. The
even zero forces both residue coordinates to have order dividing 3|n|. -/
private theorem residue_repr {α β : k} {n : ℤ} (np : n ≠ 0)
    (hx : α ≠ 0) (hy : β ≠ 0) (ax : (α^n)^3=1) (by' : (β^n)^3=1) (i : ℤ) :
    ∃ j : ℕ, α^j=α^i ∧ β^j=β^i := by
  let q := (3:ℕ)*n.natAbs
  have qp : 0 < q := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr np)
  have hi := Int.emod_nonneg i (Int.natCast_ne_zero.mpr qp.ne')
  have fix {a : k} (ha : a≠0) (eq : (a^n)^3=1) : a^(i%q).toNat=a^i := by
    rw [zfield_comm] at eq
    have u : a^q=1 := by rw [show q=3*n.natAbs by rfl,pow_mul]; exact zabs_pow_one eq
    calc
      _ = a^(i%(q:ℤ)) := by rw [←zpow_natCast,Int.toNat_of_nonneg hi]
      _ = a^(i%(q:ℤ) + (q:ℤ)*(i/q)) := by rw [zpow_add₀ ha,zpow_mul,zpow_natCast,u,one_zpow,mul_one]
      _ = _ := by rw [Int.emod_add_mul_ediv]
  exact ⟨_,fix hx ax,fix hy by'⟩

private theorem zhigh_torsion {x y : R} {m e : ℤ} (hm : Odd m) (he : Odd e)
    (zm : ZS x y m=0) (ze : ZS x y e=0) (ne : D.rd x ^ m ≠ D.rd x ^ e)
    (cm : 1+D.rd x^m*D.rd y^m=0) (ce : 1+D.rd x^e*D.rd y^e=0) :
    ∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1 := by
  obtain ⟨a,b,s⟩ := D.odd_cube (D.zsum zm) cm
  have t := (D.odd_cube (D.zsum ze) ce).2.2
  have wm : ZS (D.lf (D.rd x)) (D.lf (D.rd y)) m=0 := by
    unfold ZS
    rw [←D.lf_zp,←D.lf_zp,s]
  have we : ZS (D.lf (D.rd x)) (D.lf (D.rd y)) e=0 := by
    unfold ZS
    rw [←D.lf_zp,←D.lf_zp,t]
  obtain ⟨u,v⟩ := D.zodd_unique hm he (by simp) (by simp) zm ze wm we ne
  refine ⟨3*m.natAbs,?_,?_,?_⟩
  · apply Nat.mul_pos (by decide)
    apply Int.natAbs_pos.mpr
    rw [Int.odd_iff] at hm
    omega
  · rw [u,←map_pow D.lf,pow_mul,zabs_pow_one (by rw [zfield_comm] at a; exact a),map_one]
  · rw [v,←map_pow D.lf,pow_mul,zabs_pow_one (by rw [zfield_comm] at b; exact b),map_one]

variable [PerfectRing k 2] [CharZero R]

private theorem zhigh_principal {x : R} (hx : D.rd x ≠ 0) (h : D.Unram x) :
    ∃ u L l, x=D.lf (D.rd x)*u ∧ u=1+2*L ∧ D.rd u=1 ∧ D.Unram u ∧ D.Digit L l := by
  obtain ⟨L,e⟩ := D.odd_principal hx h.two
  have nz : D.lf (D.rd x) ≠ 0 := ((D.un _).mp (by simpa)).ne_zero
  have h' : D.Unram ((1+2*L)*D.lf (D.rd x)) := by rw [mul_comm,←e]; exact h
  have hu := h'.div (D.unram_lift _) nz
  have hL := hu.sub Teich.one.unram
  rw [add_sub_cancel_left] at hL
  obtain ⟨l,d⟩ := hL.half.digit
  exact ⟨_,L,l,e,rfl,by simp [map_ofNat,CharTwo.two_eq_zero],hu,d⟩

omit [PerfectRing k 2] [CharZero R] [CharP k 2] in
private theorem zprincipal_sum {x y u v : R}
    (ex : x=D.lf (D.rd x)*u) (ey : y=D.lf (D.rd y)*v) {j : ℤ} (z : ZS x y j=0) :
    ZPwr (D.lf (D.rd x^j)) (D.lf (D.rd y^j)) u v j=0 := by
  unfold ZS at z
  rw [ex,ey,zp_mul,zp_mul] at z
  unfold ZPwr
  rw [D.lf_zp,D.lf_zp]
  exact z

private theorem zhigh_data {u v L M : R} {l w a b e d r s : k} {i j q : ℤ}
    (eu : u=1+2*L) (ev : v=1+2*M) (hl : D.Digit L l) (hw : D.Digit M w)
    (z : ZPwr (D.lf a) (D.lf b) u v (2*i+1)=0)
    (y : ZPwr (D.lf e) (D.lf d) u v (2*j+1)=0)
    (n : ZPwr (D.lf r) (D.lf s) u v (2*q)=0)
    (qp : q ≠ 0) (ab : a+b=1) (ed : e+d=1) (rs : r+s=1)
    (cy : 1+r*s=0) (ne : a ≠ e) :
    HighData (D.rd L) (D.rd M) l w a e r s i j ((q:k)-1) := by
  subst u v
  obtain ⟨ha,ta⟩ := hl.zodd_eq hw i ab z
  obtain ⟨he,te⟩ := hl.zodd_eq hw j ed y
  obtain ⟨h0,tr⟩ := hl.zeven_eq hw q qp rs cy n
  rw [show b=1+a by grind] at ta
  rw [show d=1+e by grind] at te
  exact ⟨rs,cy,ne,ha,he,h0,ta,te,tr⟩

theorem zodd_high {m e n : ℤ} (hm : Odd m) (he : Odd e) (hn : Even n)
    (np : n≠0) (me : m<e) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (ze : ZS x y e=0) (zn : ZS x y n=0)
    (ne : D.rd x ^ m ≠ D.rd x ^ e) (cy : 1+D.rd x^n*D.rd y^n=0) :
    ∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1 := by
  obtain ⟨i,mi⟩ := hm
  obtain ⟨j,ej⟩ := he
  obtain ⟨q,nq⟩ := even_iff_two_dvd.mp hn
  have hm : Odd m := ⟨i,mi⟩
  have he : Odd e := ⟨j,ej⟩
  have qp : q ≠ 0 := by omega
  obtain ⟨tx,ty⟩ := D.zodd_unram hm he zm ze ne
  obtain ⟨u,L,l,ex,eu,ru,hu,hl⟩ := D.zhigh_principal hx tx
  obtain ⟨v,M,w,ey,ev,rv,hv,hw⟩ := D.zhigh_principal hy ty
  have ab := D.zsum zm
  have ed := D.zsum ze
  have rs := D.zsum zn
  have pm := D.zprincipal_sum ex ey zm
  have pe := D.zprincipal_sum ex ey ze
  have pn := D.zprincipal_sum ex ey zn
  have data := D.zhigh_data eu ev hl hw (i:=i) (j:=j) (q:=q)
    (by rw [←mi]; exact pm) (by rw [←ej]; exact pe) (by rw [←nq]; exact pn)
    qp ab ed rs cy ne
  by_cases z : H (D.rd L)=0
  · have h0 := data.h0
    rw [z,mul_zero,zero_add] at h0
    have z' := (mul_eq_zero.mp h0).resolve_left (zpow_ne_zero _ hy)
    exact D.zhigh_torsion hm he zm ze ne
      (one_cyclo ab (zpow_ne_zero _ hx) (zpow_ne_zero _ hy) data.ha z z')
      (one_cyclo ed (zpow_ne_zero _ hx) (zpow_ne_zero _ hy) data.he z z')
  have cast : (q:k)-1=0 ∨ (q:k)-1=1 := by
    rcases (zbinary_cast q (k:=k)) with h|h <;> grind
  obtain ⟨ax,yy,_⟩ := D.odd_cube rs cy
  obtain ⟨i',eq1,eq2⟩ := residue_repr np hx hy ax yy m
  obtain ⟨j',eq3,eq4⟩ := residue_repr np hx hy ax yy n
  obtain ⟨ij,rq,ae,ea,ar,er⟩ := data.dichotomy (zbinary_cast i) (zbinary_cast j) cast
    (α:=D.rd x) (β:=D.rd y) (n:=j') (b:=i') eq1 (by grind) eq3 eq4 z
  let t := j-i
  have et : e=m+2*t := by unfold t; omega
  have tp : t ≠ 0 := by omega
  have ht : Even t := by
    apply even_iff_two_dvd.mpr
    apply (CharP.intCast_eq_zero_iff k 2 t).mp
    unfold t
    rw [Int.cast_sub,ij,sub_self]
  have hq : Even q := by
    apply even_iff_two_dvd.mpr
    apply (CharP.intCast_eq_zero_iff k 2 q).mp
    grind
  have nz : 4*(4*(t:R)*n) ≠ 0 := by
    have nt : (t:R) ≠ 0 := Int.cast_ne_zero.mpr tp
    have nn : (n:R) ≠ 0 := Int.cast_ne_zero.mpr np
    exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) nt) nn)
  obtain ⟨U,V,hU,hV,wm,we,wn⟩ := D.zhigh_switch hu hv ru rv pm pe pn ae ea ab ed rs cy nz
  have f : 4*(4*(t:R)) ∣ 4*(4*(t:R)*n) := ⟨n,by ring⟩
  have g := (dvd_mul_left (4*(t:R)) 4).trans f
  obtain ⟨du,dv⟩ := D.zhigh_near hx hy ex ey et hm he zm ze ne hU hV (g.trans we) (g.trans wm)
  exact (z (D.zhigh_compare tp qp et nq ht hq eu ev ru rv du dv pm pe pn (f.trans wm)
    (f.trans we) wn ab ed rs cy ar er)).elim

end MSW.Place
