module

public import CKW.Cells
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace CKW
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

structure Chart (D : Place R k) where
  A : k
  B : k
  ha : A ≠ 0
  hb : B ≠ 0
  h : 1 + A + B = 0
  T : R
  U : R
  small : D.Lo T 1
  eqn : 1+D.lf A+D.lf B+T+U = 0

namespace Chart
variable {D : Place R k} (p : Chart D)
def z := p.T * D.lf p.A⁻¹
def w := p.U * D.lf p.B⁻¹
def P := 1 + D.lf p.A + D.lf p.B
def term (s b i : ℕ) := D.lf p.A * cell s b i p.z + D.lf p.B * cell s b i p.w
def eval (a b : k) (n : ℕ) := 1+D.lf a*(1+p.z)^n + D.lf b*(1+p.w)^n

theorem left_exp : D.lf p.A * p.z = p.T := by
  rw [z,mul_left_comm,D.lf_cancel p.ha,mul_one]
theorem right_exp : D.lf p.B * p.w = p.U := by
  rw [w,mul_left_comm,D.lf_cancel p.hb,mul_one]
theorem rel : p.T+p.U = -p.P := by unfold P; linear_combination p.eqn

theorem sum_term (s b : ℕ) :
    ∑ i ∈ Finset.range (s+1), p.term s b i = p.eval p.A p.B (1+3^s*b) := by
  simp only [term,eval,Finset.sum_add_distrib,← Finset.mul_sum,telescope]
  linear_combination -p.eqn - p.left_exp - p.right_exp

variable [CharP k 3] [PerfectRing k 3]
theorem p_ex : D.Ex p.P D.e := D.P_exact p.ha p.hb p.h
theorem U_lo {t : ℕ} (ht : D.Lo p.T t) (he : t ≤ D.e) : D.Lo p.U t := by
  rw [show p.U = -p.P-p.T by linear_combination p.rel]
  exact (p.p_ex.lo.neg.down he).sub ht

theorem term_lo {t s i : ℕ} (b : ℕ) (hi : i ≤ s)
    (ht : D.Lo p.T t) (he : t ≤ D.e) :
    D.Lo (p.term s b i) (D.e*(s-i)+t*3^i) := by
  have main (x : R) (h : D.Lo x t) : D.Lo (cell s b i x) (D.e*(s-i)+t*3^i) :=
    Dvd.dvd.trans ((D.at_three.pow (s-i)).lo.mul (h.pow _)) (cell_depth b hi x)
  exact ((main _ (ht.right _)).left _).add ((main _ ((p.U_lo ht he).right _)).left _)

theorem term0_form {s : ℕ} (b : ℕ) (hs : 0 < s) :
    ∃ a c : R, p.term s b 0 = 3^s*
      (-(b:R)*p.P+p.T^2*a+p.U^2*c) ∧
      D.rd a = 2*b*p.A⁻¹ ∧ D.rd c = 2*b*p.B⁻¹ := by
  obtain ⟨r,t,h⟩ := cell_zero b hs p.z
  obtain ⟨r',t',h'⟩ := cell_zero b hs p.w
  let a := 2*(b:R)+3*r+p.z*t
  let c := 2*(b:R)+3*r'+p.w*t'
  have hz : D.rd p.z = 0 := (p.small.right _).red (by decide)
  have hw : D.rd p.w = 0 := ((p.U_lo p.small D.ep).right _).red (by decide)
  have z3 : D.rd 3 = 0 := D.at_three.lo.red D.ep
  refine ⟨D.lf p.A⁻¹*a,D.lf p.B⁻¹*c,?_,?_,?_⟩
  · unfold term
    rw [h,h']
    have hx : D.lf p.A * p.z^2 = p.T^2*D.lf p.A⁻¹ := by
      rw [sq,← mul_assoc,p.left_exp,z];ring
    have hy : D.lf p.B * p.w^2 = p.U^2*D.lf p.B⁻¹ := by
      rw [sq,← mul_assoc,p.right_exp,w];ring
    unfold a c
    linear_combination (3:R)^s * ((b:R)*p.left_exp + (b:R)*p.right_exp +
      (b:R)*p.rel + (2*b+3*r+p.z*t)*hx+(2*b+3*r'+p.w*t')*hy)
  · simp only [a,map_mul,map_add,map_natCast,z3,hz,Place.rd_lf,map_ofNat _ 2]
    ring
  · simp only [c,map_mul,map_add,map_natCast,z3,hw,Place.rd_lf,map_ofNat _ 2]
    ring

theorem slope {t : ℕ} (ht : D.Ex p.T t) (he : t ≤ D.e) :
    ∃ v : R, p.U = p.T*v ∧ D.Lo (1+v) (D.e-t) := by
  obtain ⟨v,hv⟩ := ht.dvd (p.U_lo ht.lo he)
  refine ⟨v,hv,ht.cancel ?_⟩
  rw [Nat.add_sub_of_le he, mul_add,mul_one,← hv,p.rel]
  exact p.p_ex.lo.neg

end Chart
end CKW
