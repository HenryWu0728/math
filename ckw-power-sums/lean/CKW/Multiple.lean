module

public import CKW.Precision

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

variable {l : ℕ}
structure Multiple (f : Probe p) (t l : ℕ) : Prop where
  ht : D.Ex p.T t
  he : D.e = t*f.order*3^(l+1)
  hz : D.Lo (1+f.x^(3^(l+1))+f.y^(3^(l+1))) (D.e+D.cut)

theorem make_multiple (l : ℕ) (hx : D.rd f.x=f.a) (hy : D.rd f.y=f.b)
    (hz : D.Lo (1+f.x^(3^(l+1))+f.y^(3^(l+1))) (D.e+D.cut)) : ∃ t, f.Multiple t l := by
  have hx' : D.rd f.x ≠ 0 := hx ▸ f.ha
  have hy' : D.rd f.y ≠ 0 := hy ▸ f.hb
  have he : D.Ex (f.val^(3^(l+1))) D.e := by
    exact D.multi_ex hx' hy' hz
  obtain ⟨r,hr⟩ := D.at_some (show f.val ≠ 0 from fun h ↦ he.ne (by rw [h,zero_pow (by positivity)]))
  have eq := he.unique (hr.pow _)
  have rp : 0 < r := by by_contra! e; have := D.ep; rw [show r=0 by omega,zero_mul] at eq;omega
  have hr' : 2*r < D.e := by rw [eq,pow_succ]; nlinarith [show 0 < 3^l by positivity]
  obtain ⟨t,ht,ht'⟩ := f.ord_bound hr (by omega)
  have ho := hr.unique (f.order_ex ht' (by omega) (fun h ↦ by have := hr.le h; omega))
  exact ⟨t,ht',by rw [eq,ho],hz⟩

namespace Multiple
variable {f} (m : f.Multiple t l)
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

theorem formula {Z : R} (hZ : p.T^(f.order*3^(l+1))=3*Z) :
    ∃ c : k, c ≠ 0 ∧ (f.order=2 → c= -(p.A*p.B)⁻¹) ∧
    ∀ {n : ℕ} (hn : n ≤ D.e), 0 < n → n ≤ t*3^(l+1) → n ≤ D.cut →
      D.tr n Z = D.co hn (-((c⁻¹)^(3^(l+1)))) * G (D.tr n f.x) (D.tr n f.y) ^ (3^l) := by
  have ht := m.ht
  have tp := m.tp
  have he : t*f.order+t ≤ D.e := by
    rw [m.he,pow_succ]
    have h := Nat.le_mul_of_pos_right t f.ord_pos
    nlinarith [show 0 < (3:ℕ)^l by positivity]
  obtain ⟨c,hc,h2,hc'⟩ := f.leading ht m.small he
  obtain ⟨a,ha⟩ := (ht.pow f.order).dvd
    ((D.same.mp hc').down (Nat.le_add_right _ _))
  have hv : f.val = p.T^f.order*(D.lf c+a) := by linear_combination ha
  have hsmall : D.Lo a t := (ht.pow f.order).cancel (by rw [← ha];exact D.same.mp hc')
  obtain ⟨g,hg,hg'⟩ := D.cube_bridge f.x f.y l
  rw [← pow_succ,← val,hv,mul_pow,← pow_mul,hZ] at hg
  have eq : D.Lo (Z*(D.lf c+a)^(3^(l+1)) + g) D.cut := by
    apply D.at_three.cancel
    rw [mul_add,← mul_assoc,← hg]
    exact m.hz
  refine ⟨c,hc,h2,?_⟩
  intro n hn hp hq hcut
  have := D.third_char hp hn
  have hgn : D.tr n g = G (D.tr n f.x) (D.tr n f.y) ^ (3^l) := by
    have H : D.tr D.e g = D.tr D.e (G f.x f.y ^ (3^l)) := by rw [map_pow,mapG];exact hg'
    rw [((D.same.mp H).down hn).eq,map_pow,mapG]
  have e := (eq.down hcut).vanish
  have hh : D.tr n a^(3^(l+1))=0 := by rw [← map_pow];exact ((hsmall.pow _).down hq).vanish
  rw [map_add,map_mul,map_pow,map_add,D.to_co hn,add_pow_expChar_pow,hh,add_zero,hgn] at e
  have h1 : D.co hn c ^ (3^(l+1)) * D.co hn (c⁻¹) ^ (3^(l+1))=1 := by
    rw [← mul_pow,← map_mul,mul_inv_cancel₀ hc,map_one,one_pow]
  rw [map_neg,map_pow (D.co hn)]
  linear_combination (D.co hn c⁻¹)^(3^(l+1))*e - D.tr n Z*h1
