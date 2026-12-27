module

public import CKW.ProfileDLead

@[expose] public section

noncomputable section
namespace CKW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 3] [PerfectRing k 3]
variable {t n m l : ℕ} {x y : R}

omit [PerfectRing k 3] in
lemma profile_rd (D : Place R k) (h : D.Lo (1+x^(3^(l+1))+y^(3^(l+1))) (D.e+1)) :
    1+D.rd x+D.rd y=0 := by
  have hh := h.red (by have := D.ep;omega)
  exact eq_zero_of_pow_eq_zero (show (1+D.rd x+D.rd y)^(3^(l+1))=0 by
    simpa only [map_add,map_one,map_pow,add_pow_expChar_pow,one_pow] using hh)

omit [PerfectRing k 3] in
lemma profile_ex (D : Place R k) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (h : D.Lo (1+x^(3^(l+1))+y^(3^(l+1))) (D.e+1)) :
    D.Ex ((1+x+y)^(3^(l+1))) D.e := by
  have h0 := D.profile_rd h
  obtain ⟨g,he,hg⟩ := D.cube_bridge x y l
  have hg' : D.rd g ≠ 0 := by
    have hr : D.rd g = D.rd (G x y ^ (3^l)) := D.red_tr (by rw [map_pow,mapG];exact hg)
    rw [hr,map_pow,mapG,G_at h0]
    exact pow_ne_zero _ (mul_ne_zero hx hy)
  rw [← pow_succ] at he
  rw [he] at h
  apply (D.at_three.mul (D.at_unit hg')).neg.transfer (m:=D.e+1)
  · rwa [sub_neg_eq_add]
  · omega


end CKW.Place

namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical
namespace Probe
variable {p} (f : Probe p)

variable {l : ℕ}
structure Level (f : Probe p) (t l : ℕ) : Prop where
  ht : D.Ex p.T t
  he : D.e = t*f.order*3^(l+1)

theorem make_level (l : ℕ) (hx : D.rd f.x=f.a) (hy : D.rd f.y=f.b)
    (hz : D.Lo (1+f.x^(3^(l+1))+f.y^(3^(l+1))) (D.e+1)) : ∃ t, f.Level t l := by
  have hx' : D.rd f.x ≠ 0 := hx ▸ f.ha
  have hy' : D.rd f.y ≠ 0 := hy ▸ f.hb
  have he : D.Ex (f.val^(3^(l+1))) D.e := by
    exact D.profile_ex hx' hy' hz
  obtain ⟨r,hr⟩ := D.at_some (show f.val ≠ 0 from fun h ↦ he.ne (by rw [h,zero_pow (by positivity)]))
  have eq := he.unique (hr.pow _)
  have rp : 0 < r := by by_contra! e; have := D.ep; rw [show r=0 by omega,zero_mul] at eq;omega
  have hr' : 2*r < D.e := by rw [eq,pow_succ]; nlinarith [show 0 < 3^l by positivity]
  obtain ⟨t,ht,ht'⟩ := f.ord_bound hr (by omega)
  have ho := hr.unique (f.order_ex ht' (by omega) (fun h ↦ by have := hr.le h; omega))
  exact ⟨t,ht',by rw [eq,ho]⟩

namespace Level
variable {f} (m : f.Level t l)
include m
omit [CharP k 3] [PerfectRing k 3] in
theorem tp : 0 < t := m.ht.le p.small
omit [CharP k 3] [PerfectRing k 3] in
theorem bound : t*3^(l+1) ≤ D.e := by
  rw [m.he]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ f.ord_pos)
omit [CharP k 3] [PerfectRing k 3] in
theorem small : 2*t < D.e := by
  have h := m.bound
  rw [pow_succ] at h
  have := m.tp
  nlinarith [show 0 < (3:ℕ)^l by positivity]

omit [CharP k 3] [PerfectRing k 3] in
theorem ratio : ∃ Z : R, p.T^(f.order*3^(l+1))=3*Z := by
  apply D.at_three.dvd
  rw [m.he,mul_assoc]; exact m.ht.lo.pow _

theorem lc_ne : f.lc ≠ 0 := by
  have h : t*f.order+t ≤ D.e := by
    rw [m.he,pow_succ]
    have h := Nat.le_mul_of_pos_right t f.ord_pos
    nlinarith [show 0 < (3:ℕ)^l by positivity]
  exact (f.lc_spec m.ht m.small h).1

theorem Z0_ne : f.Z0 l ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero m.lc_ne)))
    (pow_ne_zero _ (mul_ne_zero f.ha f.hb))

/-- Arbitrary precision version of the congruence after division by 3.
It also gives the converse needed to construct optimal pairs. -/
theorem formula {Z : R} (hZ : p.T^(f.order*3^(l+1))=3*Z)
    {n : ℕ} (hn : n ≤ D.e) (hp : 0 < n) (hq : n ≤ t*3^(l+1)) :
    D.Lo (1+f.x^(3^(l+1))+f.y^(3^(l+1))) (D.e+n) ↔
      D.tr n Z = D.co hn (-((f.lc⁻¹)^(3^(l+1)))) * G (D.tr n f.x) (D.tr n f.y) ^ (3^l) := by
  have ht := m.ht
  have tp := m.tp
  have he : t*f.order+t ≤ D.e := by
    rw [m.he,pow_succ]
    have h := Nat.le_mul_of_pos_right t f.ord_pos
    nlinarith [show 0 < (3:ℕ)^l by positivity]
  obtain ⟨hc,hc'⟩ := f.lc_spec ht m.small he
  let c := f.lc
  obtain ⟨a,ha⟩ := (ht.pow f.order).dvd
    ((D.same.mp hc').down (Nat.le_add_right _ _))
  have hv : f.val = p.T^f.order*(D.lf c+a) := by linear_combination ha
  have hsmall : D.Lo a t := (ht.pow f.order).cancel (by rw [← ha];exact D.same.mp hc')
  obtain ⟨g,hg,hg'⟩ := D.cube_bridge f.x f.y l
  rw [← pow_succ,← val,hv,mul_pow,← pow_mul,hZ] at hg
  have eq : D.Lo (1+f.x^(3^(l+1))+f.y^(3^(l+1))) (D.e+n) ↔
      D.Lo (Z*(D.lf c+a)^(3^(l+1)) + g) n := by
    rw [hg,mul_assoc,← mul_add]
    exact ⟨D.at_three.cancel, D.at_three.lo.mul⟩
  have := D.third_char hp hn
  have hgn : D.tr n g = G (D.tr n f.x) (D.tr n f.y) ^ (3^l) := by
    have H : D.tr D.e g = D.tr D.e (G f.x f.y ^ (3^l)) := by rw [map_pow,mapG];exact hg'
    rw [((D.same.mp H).down hn).eq,map_pow,mapG]
  have hh : D.tr n a^(3^(l+1))=0 := by rw [← map_pow];exact ((hsmall.pow _).down hq).vanish
  rw [eq,← D.vanish,map_add,map_mul,map_pow,map_add,D.to_co hn,add_pow_expChar_pow,hh,add_zero,
      hgn,map_neg,map_pow (D.co hn)]
  have h1 : D.co hn c ^ (3^(l+1)) * D.co hn (c⁻¹) ^ (3^(l+1))=1 := by
    rw [← mul_pow,← map_mul,mul_inv_cancel₀ hc,map_one,one_pow]
  change _ ↔ D.tr n Z = - (D.co hn c⁻¹ ^ (3^(l+1))) * G _ _ ^ (3^l)
  constructor
  · intro e
    linear_combination (D.co hn c⁻¹)^(3^(l+1))*e - D.tr n Z*h1
  · intro e
    linear_combination (D.co hn c)^(3^(l+1))*e - G (D.tr n f.x) (D.tr n f.y) ^ (3^l)*h1

/-- At precision at most t·3^l, the constant alone suffices. -/
theorem constant {Z : R} (hZ : p.T^(f.order*3^(l+1))=3*Z)
    {n : ℕ} (hp : 0 < n) (hq : n ≤ t*3^l) :
    D.Lo (1+f.x^(3^(l+1))+f.y^(3^(l+1))) (D.e+n) ↔
      D.tr n Z = D.tr n (D.lf (f.Z0 l)) := by
  have hj := hq.trans (Nat.mul_le_mul_left t
    (Nat.pow_le_pow_right (by decide : (0:ℕ)<3) (Nat.le_succ l)))
  have he := hj.trans m.bound
  rw [m.formula hZ he hp hj]
  have lag : D.tr n f.x ^ (3^l) = D.co he f.a ^ (3^l) ∧
      D.tr n f.y ^ (3^l) = D.co he f.b ^ (3^l) := by
    have ht := m.ht.lo
    have hu := p.U_lo ht (by have := m.small;omega)
    exact ⟨Place.raise_eq he hp hq (chart_z f.ha (ht.right _) f.ax
      (by have := m.small; have := f.bound;omega)).eq,
      Place.raise_eq he hp hq (chart_z f.hb (hu.right _) f.ay
      (by have := m.small; have := f.bound;omega)).eq⟩
  have := D.third_char hp he
  rw [← G_pow,lag.1,lag.2,G_pow,← mapG,G_at f.h,D.to_co he,Z0,map_mul (D.co he) (-_) _,map_pow _ (f.a*f.b)]

theorem value {Z : R} (hZ : p.T^(f.order*3^(l+1))=3*Z)
    (h : D.Lo (1+f.x^(3^(l+1))+f.y^(3^(l+1))) (D.e+1)) :
    D.rd Z = f.Z0 l := by
  have tp := m.tp
  have e := (m.constant hZ (n:=1) (by decide) (show 0<t*3^l by positivity)).mp h
  simpa [map_sub,sub_eq_zero] using (D.same.mp e).red (by decide)

variable {j : ℕ}
omit [CharP k 3] [PerfectRing k 3] in
theorem align {g : Probe p} {u : ℕ} (r : g.Level u j) :
    t=u ∧ f.order*3^(l+1)=g.order*3^(j+1) := by
  have e := m.ht.unique r.ht
  refine ⟨e,Nat.mul_left_cancel m.tp ?_⟩
  rw [← mul_assoc,← m.he,e,← mul_assoc,← r.he]

theorem depth_limit {g : Probe p} {u : ℕ} (r : g.Level u j) (hl : l<j)
    (hf : D.Lo (1+f.x^(3^(l+1))+f.y^(3^(l+1))) (D.e+(t*3^l+1)))
    (hg : D.Lo (1+g.x^(3^(j+1))+g.y^(3^(j+1))) (D.e+(t*3^l+1))) :
    False := by
  obtain ⟨eq,h⟩ := m.align r
  subst u
  have hd : 3 ∣ f.order := by
    apply Nat.dvd_of_mul_dvd_mul_right (show 0 < 3^(l+1) by positivity)
    rw [h,mul_comm 3,← pow_succ]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega)) _
  obtain ⟨ha,hs,hne⟩ := Multiple.order_dvd hd
  obtain ⟨Z,hZ⟩ := m.ratio
  let c := f.lc
  let d := g.lc
  have hc := m.lc_ne
  let n := t*3^l+1
  have tp := m.tp
  have tq : 0 < t*3^l := by positivity
  have hn : n ≤ t*3^(l+1) := by unfold n; rw [pow_succ,← mul_assoc];omega
  have hj : n ≤ t*3^j := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl))
  have he := hn.trans m.bound
  have np : 0 < n := by unfold n;omega
  have H := (m.formula hZ he np hn).mp hf
  rw [h] at hZ
  have e := H.symm.trans ((r.formula hZ he np (hj.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))).mp hg)
  have lag : D.tr n g.x ^ (3^j) = D.co he g.a ^ (3^j) ∧
      D.tr n g.y ^ (3^j) = D.co he g.b ^ (3^j) := by
    have ht := m.ht.lo
    have hu := p.U_lo ht (by have := m.small;omega)
    exact ⟨Place.raise_eq he np hj (chart_z g.ha (ht.right _) g.ax
      (by have := m.small; have := g.bound;omega)).eq,
      Place.raise_eq he np hj (chart_z g.hb (hu.right _) g.ay
      (by have := m.small; have := g.bound;omega)).eq⟩
  have hftr : D.tr (t*2) (G f.x f.y) =
      D.tr (t*2) (D.lf (p.A*p.B)+p.T*D.lf (p.B-p.A)) := by
    have he' : t*2 ≤ D.e := by have := m.small; omega
    obtain ⟨x,y⟩ := f.linear m.ht.lo he' le_rfl
    rw [dx,f.n_one hs,ha,one_mul,mul_inv_cancel₀ p.ha,map_one,mul_one] at x
    rw [dy,f.n_one hs,f.agree ha,one_mul,mul_inv_cancel₀ p.hb,map_neg,map_one] at y
    have h0 := congrArg (D.co he') p.h
    simp only [map_add,map_one,map_zero] at h0
    rw [mapG,x,y,G_at (by linear_combination h0)]
    have z : D.tr (t*2) p.T ^ 2 = 0 := by rw [← map_pow]; exact (m.ht.lo.pow _).vanish
    simp only [map_add,map_mul,D.to_co he',map_sub]
    linear_combination -z
  have heq := Place.raise_eq (l:=l) he np (show n ≤ t*2*3^l by unfold n;nlinarith) hftr
  have := D.third_char np he
  rw [mapG,map_add,map_mul (D.tr n),add_pow_expChar_pow,mul_pow,D.to_co he,D.to_co he] at heq
  rw [heq,← G_pow,lag.1,lag.2,G_pow,← mapG, G_at g.h] at e
  let a := -c⁻¹^(3^(l+1))
  let b := -d⁻¹^(3^(j+1))
  have hc' : a * (p.B-p.A)^(3^l) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hc))) (pow_ne_zero _ (sub_ne_zero.mpr hne))
  apply hc'
  apply (Place.coeff1 he (m.ht.pow (3^l)) tq (Nat.lt_succ_self _)
    (a:=a*(p.A*p.B)^(3^l)-b*(g.a*g.b)^(3^j)) (b:=a*(p.B-p.A)^(3^l)) ?_).2
  simp only [map_sub (D.co he) (_*_ ) (_*_),map_mul (D.co he) a,map_mul (D.co he) b,
    map_pow (D.co he),map_pow (D.tr n)]
  unfold a b c d
  linear_combination e

end Level
end Probe
end CKW.Chart
