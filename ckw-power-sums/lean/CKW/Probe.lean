module

public import CKW.Tie

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical

structure Probe (p : Chart D) where
  x : R
  y : R
  a : k
  b : k
  ha : a ≠ 0
  hb : b ≠ 0
  h : 1+a+b=0
  s : ℕ
  u : ℕ
  hu : ¬3 ∣ u
  hn : ¬3 ∣ 1+3^s*u
  ax : D.Lo (x-D.lf a*(1+p.z)^(1+3^s*u)) (D.e*(s+1)+1)
  fine : D.Lo (1+x+y-p.eval a b (1+3^s*u)) (D.e*2)
  ay : D.Lo (y-D.lf b*(1+p.w)^(1+3^s*u)) (D.e*(s+1)+1)

omit [CharP k 3] [PerfectRing k 3] in
theorem chart_z {a : k} (_ha : a ≠ 0) {X T : R} {n m t : ℕ}
    (ht : D.Lo T t) (hx : D.Lo (X-D.lf a*(1+T) ^ n) m) (hm : t ≤ m) :
    D.Lo (X-D.lf a) t := by
  have h := (hx.down hm).eq
  rw [map_mul,map_pow,map_add,map_one,ht.vanish,add_zero,one_pow,mul_one] at h
  exact D.same.mp h

namespace Probe
variable {p} (f : Probe p)
def N := 1+3^f.s*f.u
def val := 1+f.x+f.y

omit [CharP k 3] [PerfectRing k 3] in
theorem bound : D.e ≤ D.e*(f.s+1)+1 := by rw [Nat.mul_add,Nat.mul_one]; omega
omit [CharP k 3] [PerfectRing k 3] in
theorem like : D.Lo (f.val-p.eval f.a f.b f.N) (D.e*(f.s+1)+1) := by
  apply D.same.mp
  unfold val eval N
  rw [map_add,map_add,map_add (D.tr _) (1+_),map_add (D.tr _) 1,f.ax.eq,f.ay.eq]

omit [CharP k 3] [PerfectRing k 3] in
theorem agree (ha : f.a=p.A) : f.b=p.B := by linear_combination f.h - p.h - ha

omit [CharP k 3] [PerfectRing k 3] in
theorem sum (ha : f.a=p.A) :
    D.Lo (f.val-∑ i ∈ Finset.range (f.s+1),p.term f.s f.u i) (D.e*(f.s+1)+1) := by
  rw [p.sum_term,← ha,← f.agree ha]; exact f.like

theorem low (h : D.Lo p.T t) (he : t ≤ D.e) : D.Lo f.val t := by
  have x := chart_z f.ha (h.right _) f.ax (he.trans f.bound)
  have y := chart_z f.hb ((p.U_lo h he).right _) f.ay (he.trans f.bound)
  have z := (D.P_exact f.ha f.hb f.h).lo.down he
  apply D.vanish.mp
  rw [val,map_add,map_add,x.eq,y.eq,← map_add,← map_add]; exact z.vanish

omit [CharP k 3] [PerfectRing k 3] in
theorem last (ha : f.a=p.A) :
    D.tr D.e f.val = D.tr D.e (p.term f.s f.u f.s) := by
  rw [((f.sum ha).down f.bound).eq,Finset.sum_range_succ,map_add]
  suffices h : D.Lo (∑ i ∈ Finset.range f.s, p.term f.s f.u i) D.e by rw [h.vanish,zero_add]
  apply Finset.dvd_sum
  intro i hi
  have his := Finset.mem_range.mp hi
  have h : (3:R) ∣ (3:R)^(f.s-i) := dvd_pow_self _ (by omega)
  have h' (z : R) : D.Lo (cell f.s f.u i z) D.e :=
    Dvd.dvd.trans D.at_three.lo ((dvd_mul_of_dvd_left h _).trans (cell_depth f.u his.le z))
  exact ((h' p.z).left _).add ((h' p.w).left _)

theorem ord_bound {r : ℕ} (hr : D.Ex f.val r) (he : r < D.e) :
    ∃ t ≤ r, D.Ex p.T t := by
  have hn : ¬D.Lo p.T (r+1) := fun h ↦ (Nat.not_succ_le_self r) (hr.le (f.low h he))
  obtain ⟨t,h⟩ := D.at_some (show p.T ≠ 0 from fun e ↦ hn (e.symm ▸ D.lzero _))
  exact ⟨t,by by_contra! h'; exact hn (h.lo.down h'),h⟩
