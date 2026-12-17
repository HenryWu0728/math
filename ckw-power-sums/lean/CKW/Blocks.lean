module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Finite polynomial expansions over an arbitrary commutative ring. -/
namespace CKW
variable {R : Type*} [CommRing R]

theorem cube_step (u v : R) :
    1 + u ^ 3 + v ^ 3 = (1 + u + v)^3 - 3 * ((1+u)*(1+v)*(u+v)) := by ring

theorem pow_first (z : R) (b : ℕ) : ∃ r : R,
    (1+z)^b = 1 + b*z + z^2*r := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨b + (1+z)*r, by rw [pow_succ,hr,Nat.cast_succ]; ring⟩

theorem pow_second (z : R) (b : ℕ) : ∃ r : R,
    2*((1+z)^b-1) = 2*b*z + b*(b-1:R)*z^2 + z^3*r := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨(b:R)*(b-1:R)+(1+z)*r, ?_⟩
    rw [pow_succ,Nat.cast_succ]
    linear_combination (1+z)*hr

private theorem near_one (z : R) (b : ℕ) : ∃ t : R, (1+z^3)^b = 1 + z^3*t := by
  obtain ⟨r,h⟩ := pow_first (z^3) b
  exact ⟨b+z^3*r, by rw [h]; ring⟩

/-- Leading term and the next coefficient up to a multiple of 3. -/
def Piece (w a b : R) : Prop := ∃ r t : R, a = b*(1+w) + w*(3*r+w*t)

private theorem piece_mul {w a b : R} (h : Piece w a b) (r t : R) :
    Piece w (a*(1+w*(3*r+w*t))) b := by
  obtain ⟨p,q,hp⟩ := h
  exact ⟨p+a*r,q+a*t,by linear_combination hp⟩

private theorem first_piece (w : R) (b : ℕ) :
    ∃ a : R, Piece w a b ∧
    ((1+w)^3)^b - (1+w^3)^b = 3*w*a := by
  induction b with
  | zero => exact ⟨0,⟨0,0,by simp⟩,by simp⟩
  | succ b ih =>
    obtain ⟨a,⟨p,q,hp⟩,h⟩ := ih
    obtain ⟨t,ht⟩ := near_one w b
    refine ⟨a*(1+w)^3+(1+w)*(1+w^3)^b,⟨p+a*(1+w),q+a*w+(1+w)*w*t,?_⟩,?_⟩
    · rw [Nat.cast_succ]
      linear_combination hp + (1+w)*ht
    · rw [pow_succ,pow_succ (1+w^3)]
      linear_combination (1+w)^3*h

theorem power_piece (w : R) (b l : ℕ) :
    ∃ a : R, Piece w a b ∧
    (1+w)^(3^(l+1)*b) - (1+w^3)^(3^l*b) = 3^(l+1)*w*a := by
  induction l with
  | zero =>
    simpa only [Nat.zero_add,pow_one,pow_zero,one_mul,← pow_mul] using first_piece w b
  | succ l ih =>
    obtain ⟨a,ha,h⟩ := ih
    let y := (1+w^3)^(3^l*b)
    let d := (3:R)^l*a
    obtain ⟨t,ht⟩ := near_one w (3^l*b)
    have hy : y = 1+w^3*t := ht
    have h' : (1+w)^(3^(l+1)*b) = y + 3*w*d := by
      dsimp [y,d]
      rw [pow_succ (3:R)] at h
      linear_combination h
    let g := 1+w*(3*(y*d+w*d^2)+w*(w*t*(y+1)))
    have hg : g = y^2+3*y*w*d+3*w^2*d^2 := by
      unfold g
      rw [hy]
      ring
    refine ⟨a*g,piece_mul ha _ _,?_⟩
    have hpow (i : ℕ) : 3^(i+1)*b = 3^i*b*3 := by ring
    rw [hpow (l+1), pow_mul, h', hpow l, pow_mul (1+w^3), hg]
    change (y + 3*w*d)^3 - y^3 = _
    unfold d
    ring
end CKW
