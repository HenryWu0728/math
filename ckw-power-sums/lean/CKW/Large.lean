module

public import CKW.Half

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
theorem linear_R {a v : R} {n : ℕ} (hv : D.Lo v t) :
    D.tr (t*2) (a*(1+v)^n) = D.tr (t*2) (a+n*(a*v)) := by
  obtain ⟨r,hr⟩ := pow_first v n
  rw [hr,show a*(1+n*v+v^2*r) = a+n*(a*v)+v^2*(a*r) by ring,
    map_add,((hv.pow 2).right _).vanish,add_zero]

theorem large (hz : D.Lo f.val (D.e*(f.s+1)+1)) (ht : D.Lo p.T D.e) : f.a ≠ p.A := by
  intro ha
  have hh := f.zero_like hz ha
  have hu := p.U_lo ht le_rfl
  have hn : D.rd (f.u:R) ≠ 0 := by
    rw [map_natCast];exact mt (CharP.cast_eq_zero_iff k 3 _).mp f.hu
  by_cases hs : f.s=0
  · rw [hs,pow_zero,one_mul,Nat.zero_add,Nat.mul_one] at hh
    have e := hh.vanish
    have he : D.e+1 ≤ D.e*2 := by have := D.ep;omega
    have x := ((D.same.mp (linear_R (a:=D.lf p.A) (n:=1+f.u)
      (show D.Lo p.z D.e from ht.right _))).down he).eq
    have y := ((D.same.mp (linear_R (a:=D.lf p.B) (n:=1+f.u)
      (show D.Lo p.w D.e from hu.right _))).down he).eq
    rw [eval,map_add,map_add,x,y,p.left_exp,p.right_exp,← map_add,← map_add] at e
    have H : D.Lo (-(f.u:R)*p.P) (D.e+1) := by
      apply D.vanish.mp
      rw [show -(f.u:R)*p.P = 1+(D.lf p.A+↑(1+f.u:ℕ)*p.T)+(D.lf p.B+↑(1+f.u:ℕ)*p.U)
        by push_cast;unfold P;linear_combination -(1+(f.u:R))*p.eqn]
      exact e
    have := ((D.at_unit hn).neg.mul p.p_ex).le H
    omega
  rw [← p.sum_term,Finset.sum_range_succ'] at hh
  have ht' : D.Lo (∑ i ∈ Finset.range f.s, p.term f.s f.u (i+1)) (D.e*(f.s+1)+1) := by
    apply Finset.dvd_sum
    intro i hi
    have his := Finset.mem_range.mp hi
    apply (p.term_lo (i:=i+1) f.u his ht le_rfl).down
    have hq : i+2 < 3^(i+1) := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [pow_succ];have := ih (Finset.mem_range.mpr (by omega)) (by omega);omega
    have e := Nat.mul_lt_mul_of_pos_left hq D.ep
    rw [show f.s+1=f.s-(i+1)+(i+2) by omega,Nat.mul_add D.e]
    omega
  have h0 : D.Lo (p.term f.s f.u 0) (D.e*(f.s+1)+1) := by simpa using hh.sub ht'
  obtain ⟨a,c,h,_,_⟩ := p.term0_form f.u (Nat.pos_of_ne_zero hs)
  have ep := D.ep
  have ex := ((D.at_unit hn).neg.mul p.p_ex).plus
    ((ht.pow 2).right a) (by omega)
  have ex' := (D.at_three.pow f.s).mul (ex.plus ((hu.pow 2).right c) (by omega))
  rw [h,Nat.mul_add,Nat.mul_one] at h0
  have := ex'.le h0;omega
