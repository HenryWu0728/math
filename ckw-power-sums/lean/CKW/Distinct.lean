module

public import CKW.Coefficients

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical
namespace Probe
variable {p} (f : Probe p)

namespace Multiple
variable {f : Probe p} {l j : ℕ} (m : f.Multiple t l)
include m

omit [CharP k 3] [PerfectRing k 3] in
theorem align {g : Probe p} {u : ℕ} (r : g.Multiple u j) :
    t=u ∧ f.order*3^(l+1)=g.order*3^(j+1) := by
  have e := m.ht.unique r.ht
  refine ⟨e,Nat.mul_left_cancel m.tp ?_⟩
  rw [← mul_assoc,← m.he,e,← mul_assoc,← r.he]

omit [PerfectRing k 3] m in
theorem order_dvd (hd : 3 ∣ f.order) : f.a=p.A ∧ 0 < f.s ∧ p.B ≠ p.A := by
  have h := f.ord_pos
  obtain ⟨ha,hs⟩ := f.ord_big (by omega)
  refine ⟨ha,hs,?_⟩
  intro e
  have h3 : (3:k)=0 := by exact CharP.cast_eq_zero k 3
  have hA : p.A=1 := sub_eq_zero.mp (by linear_combination h3-p.h+e+(p.A-1)*h3)
  have ho : f.order=3^f.s+1 := by simp [order,ha,jump,hA]
  have h0 := dvd_pow_self 3 hs.ne'
  omega

theorem diff_index {g : Probe p} {u : ℕ} (r : g.Multiple u j) (hl : l<j) : False := by
  obtain ⟨eq,h⟩ := m.align r
  subst u
  have hd : 3 ∣ f.order := by
    apply Nat.dvd_of_mul_dvd_mul_right (show 0 < 3^(l+1) by positivity)
    rw [h,mul_comm 3,← pow_succ]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega)) _
  obtain ⟨ha,hs,hne⟩ := order_dvd hd
  obtain ⟨Z,hZ⟩ := m.ratio
  obtain ⟨c,hc,_,H⟩ := m.formula hZ
  rw [h] at hZ
  obtain ⟨d,_,_,H'⟩ := r.formula hZ
  let n := t*3^l+1
  have tp := m.tp
  have tq : 0 < t*3^l := by positivity
  have hn : n ≤ t*3^(l+1) := by unfold n; rw [pow_succ,← mul_assoc];omega
  have hj : n ≤ t*3^j := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl))
  have he := hn.trans m.bound
  have np : 0 < n := by unfold n;omega
  have cut : n ≤ D.cut := by
    have := m.bound
    rw [pow_succ,← mul_assoc] at this
    unfold n Place.cut;omega
  have e := (H he np hn cut).symm.trans (H' he np (hj.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))) cut)
  have lag : D.tr n g.x ^ (3^j) = D.co he g.a ^ (3^j) ∧
      D.tr n g.y ^ (3^j) = D.co he g.b ^ (3^j) := by
    have ht := m.ht.lo
    have hu := p.U_lo ht (by have := m.small;omega)
    exact ⟨Place.raise_eq he np hj (chart_z g.ha (ht.right _) g.ax
      (by have := m.small; have := g.bound;omega)).eq,
      Place.raise_eq he np hj (chart_z g.hb (hu.right _) g.ay
      (by have := m.small; have := g.bound;omega)).eq⟩
  have hf : D.tr (t*2) (G f.x f.y) =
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
  have heq := Place.raise_eq (l:=l) he np (show n ≤ t*2*3^l by unfold n;nlinarith) hf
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
  unfold a b
  linear_combination e
