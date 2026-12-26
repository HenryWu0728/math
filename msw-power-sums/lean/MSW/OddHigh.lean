module

public import MSW.OddHighCompare

@[expose] public section

/-! Exclusion of a high cyclotomic even zero when the two odd equations
are transverse. This is Appendix B in natural indices. -/
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] (D : Place R k)
  [CharP k 2]

private theorem binary_cast (i : ℕ) : (i:k) = 0 ∨ (i:k) = 1 := by
  rcases Nat.even_or_odd i with ⟨j,rfl⟩|o
  · left; rw [Nat.cast_add,CharTwo.add_self_eq_zero]
  right
  exact odd_cast_one o

theorem one_cyclo {a b x y : k} (ab : a+b=1)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : OddQ x y a) (u : H x=0) (v : H y=0) :
    1+a*b=0 := by
  unfold OddQ at h
  unfold H at u v
  have ox : x=0 ∨ x=1 := by grind
  have oy : y=0 ∨ y=1 := by grind
  rcases ox with rfl|rfl <;> rcases oy with rfl|rfl <;> grind

private theorem high_torsion {x y : R} {m e : ℕ} (hm : Odd m) (he : Odd e)
    (zm : S x y m=0) (ze : S x y e=0) (ne : D.rd x ^ m ≠ D.rd x ^ e)
    (cm : 1+D.rd x^m*D.rd y^m=0) (ce : 1+D.rd x^e*D.rd y^e=0) :
    ∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1 := by
  obtain ⟨a,b,s⟩ := D.odd_cube (D.odd_sum zm) cm
  have t := (D.odd_cube (D.odd_sum ze) ce).2.2
  have wm : S (D.lf (D.rd x)) (D.lf (D.rd y)) m=0 := by
    unfold S
    rw [←map_pow D.lf,←map_pow D.lf,s]
  have we : S (D.lf (D.rd x)) (D.lf (D.rd y)) e=0 := by
    unfold S
    rw [←map_pow D.lf,←map_pow D.lf,t]
  obtain ⟨u,v⟩ := D.odd_unique hm he (by simp) (by simp) zm ze wm we ne
  refine ⟨m*3,?_,?_,?_⟩
  · obtain ⟨r,rfl⟩ := hm
    omega
  · rw [u,pow_mul,←map_pow D.lf,←map_pow D.lf,a,map_one]
  · rw [v,pow_mul,←map_pow D.lf,←map_pow D.lf,b,map_one]

variable [PerfectRing k 2] [CharZero R]

private theorem high_principal {x : R} (hx : D.rd x ≠ 0) (h : D.Unram x) :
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
private theorem principal_sum {x y u v : R}
    (ex : x=D.lf (D.rd x)*u) (ey : y=D.lf (D.rd y)*v) {j : ℕ} (z : S x y j=0) :
    Pwr (D.lf (D.rd x^j)) (D.lf (D.rd y^j)) u v j=0 := by
  unfold S at z
  rw [ex,ey,mul_pow,mul_pow] at z
  unfold Pwr
  rw [map_pow,map_pow]
  exact z

private theorem high_data {u v L M : R} {l w a b e d r s : k} {i j q : ℕ}
    (eu : u=1+2*L) (ev : v=1+2*M) (hl : D.Digit L l) (hw : D.Digit M w)
    (z : Pwr (D.lf a) (D.lf b) u v (2*i+1)=0)
    (y : Pwr (D.lf e) (D.lf d) u v (2*j+1)=0)
    (n : Pwr (D.lf r) (D.lf s) u v (2*q)=0)
    (qp : q ≠ 0) (ab : a+b=1) (ed : e+d=1) (rs : r+s=1)
    (cy : 1+r*s=0) (ne : a ≠ e) :
    HighData (D.rd L) (D.rd M) l w a e r s i j ((q:k)-1) := by
  subst u v
  obtain ⟨ha,ta⟩ := hl.odd_eq hw i ab z
  obtain ⟨he,te⟩ := hl.odd_eq hw j ed y
  obtain ⟨h0,tr⟩ := hl.even_eq hw q qp rs cy n
  rw [show b=1+a by grind] at ta
  rw [show d=1+e by grind] at te
  exact ⟨rs,cy,ne,ha,he,h0,ta,te,tr⟩

theorem odd_high {m e n : ℕ} (hm : Odd m) (he : Odd e) (hn : Even n)
    (np : 0<n) (me : m<e) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (ze : S x y e=0) (zn : S x y n=0)
    (ne : D.rd x ^ m ≠ D.rd x ^ e) (cy : 1+D.rd x^n*D.rd y^n=0) :
    ∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1 := by
  obtain ⟨i,mi⟩ := hm
  obtain ⟨j,ej⟩ := he
  obtain ⟨q,nq⟩ := even_iff_two_dvd.mp hn
  have hm : Odd m := ⟨i,mi⟩
  have he : Odd e := ⟨j,ej⟩
  have qp : q ≠ 0 := by omega
  obtain ⟨tx,ty⟩ := D.odd_unram hm he zm ze ne
  obtain ⟨u,L,l,ex,eu,ru,hu,hl⟩ := D.high_principal hx tx
  obtain ⟨v,M,w,ey,ev,rv,hv,hw⟩ := D.high_principal hy ty
  have ab := D.odd_sum zm
  have ed := D.odd_sum ze
  have rs := D.odd_sum zn
  have pm := D.principal_sum ex ey zm
  have pe := D.principal_sum ex ey ze
  have pn := D.principal_sum ex ey zn
  have data := D.high_data eu ev hl hw (i:=i) (j:=j) (q:=q)
    (by rw [←mi]; exact pm) (by rw [←ej]; exact pe) (by rw [←nq]; exact pn)
    qp ab ed rs cy ne
  by_cases z : H (D.rd L)=0
  · have h0 := data.h0
    rw [z,mul_zero,zero_add] at h0
    have z' := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hy)
    exact D.high_torsion hm he zm ze ne
      (one_cyclo ab (pow_ne_zero _ hx) (pow_ne_zero _ hy) data.ha z z')
      (one_cyclo ed (pow_ne_zero _ hx) (pow_ne_zero _ hy) data.he z z')
  have cast : (q:k)-1=0 ∨ (q:k)-1=1 := by
    rcases (binary_cast q (k:=k)) with h|h <;> grind
  obtain ⟨ij,rq,ae,ea,ar,er⟩ := data.dichotomy (binary_cast i) (binary_cast j) cast
    (α:=D.rd x) (β:=D.rd y) (n:=n) (b:=m) rfl (by grind) rfl rfl z
  let t := j-i
  have et : e=m+2*t := by unfold t; omega
  have tp : t ≠ 0 := by omega
  have ht : Even t := by
    apply even_iff_two_dvd.mpr
    apply (CharP.cast_eq_zero_iff k 2 t).mp
    unfold t
    rw [Nat.cast_sub (by omega),ij,sub_self]
  have hq : Even q := by
    apply even_iff_two_dvd.mpr
    apply (CharP.cast_eq_zero_iff k 2 q).mp
    grind
  have nz : 4*(4*(t:R)*n) ≠ 0 := by
    have nt : (t:R) ≠ 0 := Nat.cast_ne_zero.mpr tp
    have nn : (n:R) ≠ 0 := Nat.cast_ne_zero.mpr np.ne'
    exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) nt) nn)
  obtain ⟨U,V,hU,hV,wm,we,wn⟩ := D.high_switch hu hv ru rv pm pe pn ae ea ab ed rs cy nz
  have f : 4*(4*(t:R)) ∣ 4*(4*(t:R)*n) := ⟨n,by ring⟩
  have g := (dvd_mul_left (4*(t:R)) 4).trans f
  obtain ⟨du,dv⟩ := D.high_near hx hy ex ey et hm he zm ze ne hU hV (g.trans we) (g.trans wm)
  exact (z (D.high_compare tp qp et nq ht hq eu ev ru rv du dv pm pe pn (f.trans wm)
    (f.trans we) wn ab ed rs cy ar er)).elim

end MSW.Place
