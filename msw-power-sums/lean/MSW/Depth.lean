module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Teichmuller
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Integral depths, measured in units of a uniformizer. -/
noncomputable section
namespace MSW
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

def S (x y : R) (j : ℕ) : R := 1+x^j+y^j

structure Place (R k : Type*) [CommRing R] [IsDomain R] [Field k] where
  π : R
  pn : π ≠ 0
  rd : R →+* k
  ker : ∀ x, rd x = 0 ↔ π ∣ x
  un : ∀ x, rd x ≠ 0 ↔ IsUnit x
  lf : k →*₀ R
  sec : ∀ x, rd (lf x) = x
  dec : ∀ x : R, x ≠ 0 → ∃ (t : ℕ) (u : R), rd u ≠ 0 ∧ x = π^t*u
  e : ℕ
  ep : 0 < e
  two : ∃ u, rd u ≠ 0 ∧ (2:R) = π^e*u

namespace Place
variable (D : Place R k)
def Lo (x : R) (n : ℕ) := D.π^n ∣ x
def Ex (x : R) (n : ℕ) := ∃ u : R, D.rd u ≠ 0 ∧ x = D.π^n*u

@[simp] theorem rd_lf (x : k) : D.rd (D.lf x) = x := D.sec x
@[simp] theorem rd_pi : D.rd D.π = 0 := (D.ker _).mpr dvd_rfl
theorem notunit : ¬ IsUnit D.π := by simp [← D.un]

variable {D} {n m l : ℕ} {x y z : R}

theorem Lo.down (h : D.Lo x n) (hl : m ≤ n) : D.Lo x m := (pow_dvd_pow _ hl).trans h
theorem Lo.add (h : D.Lo x n) (g : D.Lo y n) : D.Lo (x+y) n := dvd_add h g
theorem Lo.sub (h : D.Lo x n) (g : D.Lo y n) : D.Lo (x-y) n := dvd_sub h g
theorem Lo.neg (h : D.Lo x n) : D.Lo (-x) n := dvd_neg.mpr h
theorem Lo.left (h : D.Lo x n) (a : R) : D.Lo (a*x) n := dvd_mul_of_dvd_right h _
theorem Lo.right (h : D.Lo x n) (a : R) : D.Lo (x*a) n := dvd_mul_of_dvd_left h _
theorem Lo.mul (h : D.Lo x n) (g : D.Lo y m) : D.Lo (x*y) (n+m) := by
  unfold Lo; rw [pow_add]; exact mul_dvd_mul h g
theorem Lo.pow (h : D.Lo x n) (m : ℕ) : D.Lo (x^m) (n*m) := by
  unfold Lo; rw [pow_mul]; exact pow_dvd_pow_of_dvd h m
theorem Lo.red (h : D.Lo x n) (hn : 0 < n) : D.rd x = 0 :=
  (D.ker x).mpr (by simpa [Lo] using h.down (show 1 ≤ n from hn))

theorem Ex.lo (h : D.Ex x n) : D.Lo x n := by
  obtain ⟨u,_,hu⟩ := h
  exact ⟨u,hu⟩
theorem Ex.ne (h : D.Ex x n) : x ≠ 0 := by
  obtain ⟨u,hn,rfl⟩ := h
  exact mul_ne_zero (pow_ne_zero _ D.pn) ((D.un _).mp hn).ne_zero
theorem Ex.le (h : D.Ex x n) (g : D.Lo x m) : m ≤ n := by
  obtain ⟨u,hn,rfl⟩ := h
  exact (pow_dvd_pow_iff D.pn D.notunit).mp (((D.un _).mp hn).dvd_mul_right.mp g)
theorem Ex.unique (h : D.Ex x n) (g : D.Ex x m) : n = m :=
  Nat.le_antisymm (g.le h.lo) (h.le g.lo)
theorem Ex.mul (h : D.Ex x n) (g : D.Ex y m) : D.Ex (x*y) (n+m) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u*v,by rw [map_mul]; exact mul_ne_zero hu hv,by rw [pow_add]; ring⟩
theorem Ex.pow (h : D.Ex x n) (m : ℕ) : D.Ex (x^m) (n*m) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u^m, by rw [map_pow]; exact pow_ne_zero _ hu, by rw [pow_mul,mul_pow]⟩
theorem Ex.neg (h : D.Ex x n) : D.Ex (-x) n := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨-u, by simpa, by ring⟩
theorem Ex.dvd (h : D.Ex x n) (g : D.Lo y n) : x ∣ y := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv⟩ := (isUnit_iff_dvd_one.mp ((D.un _).mp hu))
  obtain ⟨w,rfl⟩ := g
  exact ⟨v*w,by linear_combination D.π^n*w*hv⟩
theorem Ex.plus (h : D.Ex x n) (g : D.Lo y m) (h' : n < m) : D.Ex (x+y) n := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g.down (show n+1 ≤ m from h')
  exact ⟨u+D.π*w,by simpa,by rw [pow_succ]; ring⟩
theorem Ex.transfer (h : D.Ex x n) (g : D.Lo (y-x) m) (h' : n < m) : D.Ex y n := by
  simpa using h.plus g h'
theorem Ex.cancel (h : D.Ex x n) (g : D.Lo (x*y) (n+m)) : D.Lo y m := by
  obtain ⟨u,hu,rfl⟩ := h
  unfold Lo at g
  rw [pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ D.pn)] at g
  exact ((D.un _).mp hu).dvd_mul_left.mp g

variable (D)
theorem low (x : R) : D.Lo x 0 := by simp [Lo]
theorem lzero (n : ℕ) : D.Lo 0 n := dvd_zero _
theorem at_unit (h : D.rd x ≠ 0) : D.Ex x 0 := ⟨x,h,by simp⟩
theorem at_two : D.Ex 2 D.e := D.two
theorem at_some (h : x ≠ 0) : ∃ t, D.Ex x t := D.dec _ h
theorem small (h : D.rd x = 0) : D.Lo x 1 := by simpa [Lo] using (D.ker _).mp h
theorem exact_of (h : D.Lo x n) (g : ¬ D.Lo x (n+1)) : D.Ex x n := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨u,fun e ↦ g ?_,rfl⟩
  unfold Lo; rw [pow_succ]
  exact mul_dvd_mul_left _ ((D.ker _).mp e)

end Place
end MSW
