module

public import CKW.Base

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

/-- Leading coefficient of the reduced local expansion. -/
def lc : k :=
  if f.a=p.A then
    if f.s=0 then -(p.A*p.B)⁻¹ else
    if p.A^(3^f.s)=p.A then -((f.u:k)*(p.A*p.B)⁻¹^(3^f.s))
    else (f.u:k)*(p.A*p.B)⁻¹^(3^f.s)*(p.A^(3^f.s)-p.A)
  else f.dx + f.dy

def Z0 (l : ℕ) := -(f.lc⁻¹^(3^(l+1))) * (f.a*f.b)^(3^l)

theorem lc_spec (ht : D.Ex p.T t) (he : 2*t < D.e)
    (hb : t*f.order+t ≤ D.e) :
    f.lc ≠ 0 ∧
      D.tr (t*f.order+t) f.val = D.tr (t*f.order+t) (p.T^f.order*D.lf f.lc) := by
  have tp := ht.le p.small
  by_cases ha : f.a=p.A
  · have ho : f.order=p.jump f.s := ite_eq_left ha
    by_cases hs : f.s=0
    · rw [ho,hs,p.jump_zero] at hb ⊢
      obtain ⟨x,y⟩ := f.quadratic ht.lo hb (by omega) (by omega) hs ha
      rw [lc,ite_eq_left ha,ite_eq_left hs]
      refine ⟨neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero p.ha p.hb)),?_⟩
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
    rw [lc,ite_eq_left ha,ite_eq_right hs]
    by_cases hw : p.A^(3^f.s)=p.A
    · rw [ite_eq_left hw]
      refine ⟨neg_ne_zero.mpr hc,?_⟩
      change _ = D.tr _ (p.T^f.order*D.lf (-c))
      have h' : f.order=3^f.s+1 := ho.trans (ite_eq_left hw)
      rw [hmain,show w=0 from sub_eq_zero.mpr hw,map_zero,zero_sub,
        h',pow_succ]
      simp only [map_mul,map_neg,D.to_co (show t*(3^f.s+1)+t ≤ D.e by rwa [← h'])]
      ring
    · rw [ite_eq_right hw]
      refine ⟨mul_ne_zero hc (sub_ne_zero.mpr hw),?_⟩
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
    rw [lc,ite_eq_right ha]
    refine ⟨(f.diff_pair ht (by omega) ha).1,?_⟩
    rw [val,map_add,map_add,map_one,x,y,map_mul (D.tr _),D.to_co hb,map_add]
    have h := congrArg (D.co hb) f.h
    rw [map_add,map_add,map_one,map_zero] at h
    linear_combination h

end Probe
end CKW.Chart
