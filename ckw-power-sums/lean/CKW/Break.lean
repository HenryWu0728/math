module

public import Std

@[expose] public section

/- Numerical part of Sections 4 and 5 only.
   The order formula and valuation comparison are inputs, not proved here. -/
namespace CKWBreak

def AllowedOrder (h : Nat) : Prop :=
  ∃ s : Nat, 3^s ≤ h ∧ h ≤ 3^s + 1

theorem noLargeBreak {i h : Nat} (hi : 0 < i) (shape : AllowedOrder h)
    (lo : 2 * 3^i ≤ h + 1) (up : h ≤ 2 * 3^i + 1) : False := by
  obtain ⟨s, hs, hs'⟩ := shape
  have hi' : 3^1 ≤ (3:Nat)^i := Nat.pow_le_pow_right (by decide) hi
  by_cases e : s ≤ i
  · have := Nat.pow_le_pow_right (n:=3) (by decide) e
    omega
  · have hsi : (3:Nat)^(i+1) ≤ 3^s := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at hsi
    omega

theorem uniqueBreak {i k h : Nat} (hi : 0 < i) (hk : 0 < k)
    (shape : AllowedOrder h)
    (lo : 2 * 3^i ≤ 3^k * h + 1) (up : 3^k * h ≤ 2 * 3^i + 1) :
    i = k ∧ h = 2 := by
  have eq : 3^k * h = 2 * 3^i := by
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => omega
      | succ i =>
        rw [Nat.pow_succ 3 k, Nat.mul_right_comm (3^k) 3 h, Nat.pow_succ 3 i] at lo up ⊢
        omega
  have hp : 1 ≤ h := by
    obtain ⟨s, hs, _⟩ := shape
    exact Nat.le_trans (Nat.pow_pos (by decide : 0 < 3)) hs
  have hki : k ≤ i := by
    by_cases e : k ≤ i
    · exact e
    · have e' : (3:Nat)^(i+1) ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at e'
      have lb := Nat.mul_le_mul_left (3^k) hp
      rw [Nat.mul_one] at lb
      have : 0 < (3:Nat)^i := Nat.pow_pos (by decide)
      omega
  have fact : (3:Nat)^i = 3^k * 3^(i-k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hki]
  rw [fact, Nat.mul_left_comm 2] at eq
  have hval := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 3)) eq
  by_cases same : i = k
  · subst i
    simp at hval
    exact ⟨rfl, hval⟩
  · exact False.elim (noLargeBreak (i:=i-k) (by omega) shape (by omega) (by omega))

end CKWBreak
