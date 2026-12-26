module

public import MSW.Depth
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Int.ModEq

@[expose] public section
namespace MSW

/-- Companion recurrence, with the coefficients stored in descending order. -/
structure Rec where
  r : ℤ
  s : ℤ
  t : ℤ

namespace Rec
abbrev V := ℤ × ℤ × ℤ

variable (C : Rec)

def start : V := (3,C.r,C.r*C.r+2*C.s)

def step (x : V) : V := (x.2.1,x.2.2,C.r*x.2.2+C.s*x.2.1+C.t*x.1)

def run (x : V) : ℕ → V
  | 0 => x
  | n+1 => C.step (run x n)

def tr (n : ℕ) : ℤ := (C.run C.start n).1

theorem add (v : V) (m n : ℕ) :
    C.run v (m+n) = C.run (C.run v m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,run,ih,run]

theorem lin (v w : V) (a : ℤ) (n : ℕ) :
    C.run (v+a • w) n = C.run v n + a • C.run w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run,ih,step]
    ext <;> simp
    ring

def Cycle (d : ℕ) (P : ℤ) := ∀ v : V, ∃ w : V, C.run v d = v + P • w

variable {C} {d p : ℕ} {P : ℤ} {x y z : V}

theorem Cycle.expansion (h : C.Cycle d P) (e : C.run x d = x + P • y)
    (f : C.run y d = y + P • z) (m : ℕ) :
    ∃ w : V, C.run x (d*m) =
      x + ((m:ℤ)*P) • y + ((m.choose 2:ℤ)*P^2) • z + (P^3) • w := by
  induction m with
  | zero => exact ⟨0, by simp [run]⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨u,hu⟩ := h z
    refine ⟨(m.choose 2:ℤ) • u + C.run w d,?_⟩
    rw [Nat.mul_succ,C.add,hw,C.lin,C.lin,C.lin,e,f,hu,
      Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    module

theorem Cycle.lift (h : C.Cycle d P) (hp : p.Prime) (gt : 2 < p) (dv : (p:ℤ) ∣ P)
    (e : C.run x d = x + P • y) :
    ∃ w : V, C.run x (d*p) = x + (P*p) • (y + (p:ℤ) • w) := by
  obtain ⟨z,f⟩ := h y
  obtain ⟨w,hw⟩ := h.expansion e f p
  have dv2 : p ∣ p.choose 2 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    rw [Nat.choose_two_right,show p-1=k*2 by omega,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0<2)]
    exact dvd_mul_right _ _
  obtain ⟨j,hj⟩ := dv2
  obtain ⟨l,rfl⟩ := dv
  refine ⟨((j:ℤ)*l) • z + (l^2) • w,?_⟩
  rw [hw,hj,Nat.cast_mul]
  module

theorem Cycle.noReturn (hp : p.Prime) (gt : 2 < p) (m : ℕ) (hm : 0 < m)
    (h : C.Cycle d P) (dv : (p:ℤ) ∣ P) (nz : P ≠ 0)
    (e : C.run x d = x + P • y) (ne : ¬ (p:ℤ) ∣ y.1) :
    (C.run x (d*m)).1 ≠ x.1 := by
  induction m using Nat.strong_induction_on generalizing d P y with
  | ind m ih =>
  by_cases dm : p ∣ m
  · obtain ⟨w,hw⟩ := h.lift hp gt dv e
    have h' : C.Cycle (d*p) (P*p) := by
      intro v
      obtain ⟨u,hu⟩ := h v
      obtain ⟨z,hz⟩ := h.lift hp gt dv hu
      exact ⟨_,hz⟩
    have ne' : ¬ (p:ℤ) ∣ (y + (p:ℤ) • w).1 := by
      simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
      exact fun he ↦ ne ((dvd_add_left (dvd_mul_right (p:ℤ) w.1)).mp he)
    rw [← Nat.mul_div_cancel' dm,← Nat.mul_assoc]
    exact ih (m/p) (Nat.div_lt_self hm hp.one_lt) (Nat.div_pos (Nat.le_of_dvd hm dm) hp.pos) h'
      (dvd_mul_of_dvd_left dv _) (mul_ne_zero nz (by exact_mod_cast hp.ne_zero)) hw ne'
  obtain ⟨z,f⟩ := h y
  obtain ⟨w,hw⟩ := h.expansion e f m
  intro eq
  rw [hw] at eq
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul] at eq
  have he : (m:ℤ)*y.1 = P * (-↑(m.choose 2)*z.1-P*w.1) := by
    apply mul_left_cancel₀ nz
    linear_combination eq
  have hd := dv.trans (show P ∣ (m:ℤ)*y.1 from ⟨_,he⟩)
  exact ne (((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_left
    (mt Int.natCast_dvd_natCast.mp dm))
end Rec
end MSW
