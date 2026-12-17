module

public import CKW.One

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

omit [CharP k 3] [PerfectRing k 3] in
theorem zero_like (hz : f.val=0) (ha : f.a=p.A) :
    D.Lo (p.eval p.A p.B (1+3^f.s*f.u)) (D.e*(f.s+1)+1) := by
  have h := f.like
  rw [hz,zero_sub,ha,f.agree ha] at h
  simpa [N] using h.neg

theorem half (hz : f.val=0) (ht : D.Ex p.T t) (he : D.e=t*2) (hs : 0 < f.s)
    (hZ : p.A=1 → ∃ w, p.T^2=3*w ∧ D.rd w=1) : False := by
  have tp := ht.le p.small
  have ha : f.a=p.A := by
    by_contra h;exact (f.diff_pair ht (by omega) h).2.2.ne hz
  have hp := p.pair_lo (i:=0) ht (by simpa) hs (f.zero_like hz ha)
  rw [Nat.sub_zero] at hp
  obtain ⟨a,c,eq,ha',hc⟩ := p.term0_form f.u hs
  have h0 : D.Lo (p.term f.s f.u 0) (D.e*(f.s+1)) := by
    rw [eq,Nat.mul_add,Nat.mul_one]
    apply (D.at_three.pow f.s).lo.mul
    exact ((p.p_ex.lo.left _).add (((ht.lo.pow 2).down he.le).right _)).add
      ((((p.U_lo ht.lo (by omega)).pow 2).down he.le).right _)
  have h1 := p.high_ex ht (by omega) (show 0 < 1 by decide) hs f.hu
  have hX : D.e*(f.s-1)+t*4 = D.e*(f.s+1) := by
    rw [show f.s+1=f.s-1+2 by omega,Nat.mul_add D.e];omega
  have hfix : p.A^3=p.A := by
    by_contra h
    have hl : D.Lo (p.term f.s f.u 1) (D.e*(f.s+1)) := by
      simpa using (hp.down (Nat.le_succ _)).sub h0
    rw [jump,pow_one,ite_eq_right h] at h1
    have := h1.le hl; omega
  obtain ⟨hA,hB⟩ := p.fixed hfix
  obtain ⟨w,hw,hw'⟩ := hZ hA
  obtain ⟨v,hv,hl⟩ := p.slope ht (by omega)
  have hvm : D.rd v = -1 := by
    have h := hl.red (by omega)
    rw [map_add,map_one] at h
    linear_combination h
  have hP : p.P=3 := by rw [P,hA,hB,map_one];ring
  have H : D.Lo (p.term f.s f.u 0) (D.e*(f.s+1)+1) := by
    have hred : D.rd (-(f.u:R)+w*a+w*v^2*c) = 0 := by
      simp only [map_add,map_neg,map_natCast,map_mul,map_pow,hw',hvm,ha',hc,hA,hB,inv_one]
      have h3 : (3:k)=0 := by exact CharP.cast_eq_zero k 3
      linear_combination (f.u:k)*h3
    rw [eq,hP,hv,mul_pow,hw,show (3:R)^f.s*(-(f.u:R)*3+3*w*a+(3*w*v^2)*c)=
      3^(f.s+1)*(-(f.u:R)+w*a+w*v^2*c) by rw [pow_succ];ring]
    exact (D.at_three.pow _).lo.mul (D.small hred)
  have hl' : D.Lo (p.term f.s f.u 1) (D.e*(f.s+1)+1) := by simpa using hp.sub H
  rw [jump,pow_one,ite_eq_left hfix] at h1
  have := h1.le hl';omega
