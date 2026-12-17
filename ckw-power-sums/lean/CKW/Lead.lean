module

public import CKW.Taylor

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

def order := if f.a = p.A then p.jump f.s else 1

omit [CharP k 3] [PerfectRing k 3] in
theorem shape : CKWBreak.AllowedOrder f.order := by
  unfold order; split
  · exact ⟨_,p.jump_bound f.s⟩
  · exact ⟨0,by decide,by decide⟩

omit [CharP k 3] [PerfectRing k 3] in
theorem ord_pos : 0 < f.order := by
  obtain ⟨j,h,_⟩ := f.shape
  exact lt_of_lt_of_le (by positivity) h

omit [CharP k 3] [PerfectRing k 3] in
theorem ord_two (h : f.order = 2) : f.a=p.A ∧ f.s=0 := by
  unfold order at h; split at h
  next e =>
    refine ⟨e,?_⟩
    by_contra hn
    have a : 3 ≤ 3^f.s := Nat.pow_le_pow_right (n:=3) (by decide) (Nat.pos_of_ne_zero hn)
    have := p.jump_bound f.s
    omega
  next => contradiction

omit [CharP k 3] [PerfectRing k 3] in
theorem ord_big (h : 2 < f.order) : f.a=p.A ∧ 0 < f.s := by
  unfold order at h; split at h
  next e =>
    refine ⟨e,?_⟩
    by_contra! hn
    rw [show f.s=0 by omega,p.jump_zero] at h;omega
  next => omega

theorem order_ex (ht : D.Ex p.T t) (he : 2*t < D.e) (hr : ¬D.Lo f.val D.e) :
    D.Ex f.val (t*f.order) := by
  unfold order; split
  next ha =>
    by_cases h : f.s=0
    · rw [h,p.jump_zero]; exact (f.quad_ex ht he h ha).2
    have hh := p.high_ex ht he.le (Nat.pos_of_ne_zero h) le_rfl f.hu
    rw [Nat.sub_self,mul_zero,zero_add] at hh
    apply hh.of_tr (f.last ha).symm
    by_contra! he'
    exact hr ((hh.lo.down he').of_tr (f.last ha).symm)
  next ha =>
    rw [Nat.mul_one]
    exact (f.diff_pair ht (by omega) ha).2.2

theorem leading (ht : D.Ex p.T t) (he : 2*t < D.e)
    (hb : t*f.order+t ≤ D.e) :
    ∃ c : k, c ≠ 0 ∧ (f.order=2 → c= -(p.A*p.B)⁻¹) ∧
      D.tr (t*f.order+t) f.val = D.tr (t*f.order+t) (p.T^f.order*D.lf c) := by
  have tp := ht.le p.small
  by_cases ha : f.a=p.A
  · have ho : f.order=p.jump f.s := ite_eq_left ha
    by_cases hs : f.s=0
    · rw [ho,hs,p.jump_zero] at hb ⊢
      obtain ⟨x,y⟩ := f.quadratic ht.lo hb (by omega) (by omega) hs ha
      refine ⟨_,neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero p.ha p.hb)),fun _ ↦ rfl,?_⟩
      rw [val,map_add,map_add,map_one,x,y,map_mul (D.tr _),map_pow (D.tr _),
        D.to_co hb,← p.inv_sum,map_add]
      have h := congrArg (D.co hb) p.h
      rw [map_add,map_add,map_one,map_zero] at h
      linear_combination h
    have hs' := Nat.pos_of_ne_zero hs
    have hq : 3 ≤ 3^f.s := Nat.pow_le_pow_right (n:=3) (by decide) hs'
    obtain ⟨v,hv,hl⟩ := p.slope ht (by omega)
    obtain ⟨u,hu,hr⟩ := p.higher hv hl ht.lo he.le hs' le_rfl f.u
    rw [Nat.sub_self,pow_zero,one_mul] at hu
    let c := (f.u:k)*(p.A*p.B)⁻¹^(3^f.s)
    have hc : c ≠ 0 := mul_ne_zero (mt (CharP.cast_eq_zero_iff k 3 f.u).mp f.hu)
      (pow_ne_zero _ (inv_ne_zero (mul_ne_zero p.ha p.hb)))
    have he' : 2*t ≤ D.e := he.le
    let w := p.A^(3^f.s)-p.A
    have eq : D.tr (2*t) u = D.tr (2*t) (D.lf c*(D.lf w-p.T)) := by
      rw [hr he' (by nlinarith),map_mul,map_sub (D.tr _),D.to_co he',D.to_co he']
      unfold c w; rw [map_mul,map_natCast]
    have hmain : D.tr (t*f.order+t) f.val =
        D.tr (t*f.order+t) (p.T^(3^f.s)*(D.lf c*(D.lf w-p.T))) := by
      rw [((D.same.mp (f.last ha)).down hb).eq,hu]
      apply D.same.mpr
      rw [← mul_sub]
      have H := p.jump_bound f.s
      exact ((ht.lo.pow _).mul (D.same.mp eq)).down (by rw [ho]; nlinarith)
    have ho2 : f.order ≠ 2 := fun e ↦ hs (f.ord_two e).2
    by_cases hw : p.A^(3^f.s)=p.A
    · refine ⟨-c,neg_ne_zero.mpr hc,fun h ↦ (ho2 h).elim,?_⟩
      have h' : f.order=3^f.s+1 := ho.trans (ite_eq_left hw)
      rw [hmain,show w=0 from sub_eq_zero.mpr hw,map_zero,zero_sub,
        h',pow_succ]
      simp only [map_mul,map_neg,D.to_co (show t*(3^f.s+1)+t ≤ D.e by rwa [← h'])]
      ring
    · refine ⟨c*w,mul_ne_zero hc (sub_ne_zero.mpr hw),fun h ↦ (ho2 h).elim,?_⟩
      have h' : f.order=3^f.s := ho.trans (ite_eq_right hw)
      rw [hmain,h',map_mul D.lf c w]
      apply D.same.mpr
      rw [show p.T^(3^f.s)*(D.lf c*(D.lf w-p.T))-p.T^(3^f.s)*(D.lf c*D.lf w)=
          -(p.T^(3^f.s)*p.T)*D.lf c by ring]
      exact ((ht.lo.pow _).mul ht.lo).neg.right _
  · have ho : f.order=1 := ite_eq_right ha
    rw [ho,mul_one] at hb ⊢
    rw [pow_one]
    obtain ⟨x,y⟩ := f.linear ht.lo hb (by omega)
    refine ⟨_,(f.diff_pair ht (by omega) ha).1,by omega,?_⟩
    rw [val,map_add,map_add,map_one,x,y,map_mul (D.tr _),D.to_co hb,map_add]
    have h := congrArg (D.co hb) f.h
    rw [map_add,map_add,map_one,map_zero] at h
    linear_combination h
