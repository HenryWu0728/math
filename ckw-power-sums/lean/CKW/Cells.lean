module

public import CKW.Approx

@[expose] public section

namespace CKW
variable {R : Type*} [CommRing R]

def stage (s b i : ℕ) (z : R) :=
  (1+z)*(1+z^(3^i))^(if i ≤ s then 3^(s-i)*b else 0)

def cell (s b i : ℕ) (z : R) := stage s b i z - stage s b (i+1) z

lemma telescope (s b : ℕ) (z : R) :
    ∑ i ∈ Finset.range (s+1), cell s b i z = (1+z)^(1+3^s*b) - (1+z) := by
  have h := Finset.sum_range_sub' (fun i ↦ stage s b i z) (s+1)
  simpa only [cell,stage,not_le.mpr (Nat.lt_succ_self _),ite_false,Nat.zero_le,ite_true,
    Nat.sub_zero,pow_zero,pow_one,mul_one,pow_add (1+z) 1] using h

theorem cell_expansion {s i : ℕ} (b : ℕ) (hi : i ≤ s) (z : R) :
    ∃ r : R, cell s b i z =
      3^(s-i)*(1+z)*z^(3^i)*(b+z^(3^i)*r) := by
  rcases hi.eq_or_lt with h|h
  · subst i
    obtain ⟨r,hr⟩ := pow_first (z^(3^s)) b
    refine ⟨r,?_⟩
    simp only [cell,stage,le_refl,ite_true,not_le.mpr (Nat.lt_succ_self _),ite_false,
      Nat.sub_self,pow_zero,one_mul,mul_one,hr]
    ring
  · obtain ⟨a,⟨r,t,ha⟩,he⟩ := power_piece (z^(3^i)) b (s-(i+1))
    rw [show s-(i+1)+1 = s-i by omega, ← pow_mul z, ← pow_succ, ha] at he
    refine ⟨b+3*r+z^(3^i)*t,?_⟩
    simp only [cell,stage,ite_eq_left hi,ite_eq_left (show i+1 ≤ s from h)]
    linear_combination (1+z)*he

theorem cell_zero {s : ℕ} (b : ℕ) (hs : 0 < s) (z : R) :
    ∃ r t : R, cell s b 0 z =
      3^s*(b*z+z^2*(2*b+3*r+z*t)) := by
  obtain ⟨a,⟨r,t,ha⟩,he⟩ := power_piece z b (s-1)
  rw [Nat.sub_add_cancel hs, ha] at he
  refine ⟨r,b+3*r+t+z*t,?_⟩
  simp only [cell,stage,ite_eq_left (Nat.zero_le s),ite_eq_left (show 0+1 ≤ s from hs),Nat.sub_zero,
    pow_zero,pow_one,Nat.zero_add]
  linear_combination (1+z)*he

theorem cell_depth {s i : ℕ} (b : ℕ) (hi : i ≤ s) (z : R) :
    (3:R)^(s-i)*z^(3^i) ∣ cell s b i z := by
  obtain ⟨r,h⟩ := cell_expansion b hi z
  exact ⟨(1+z)*(b+z^(3^i)*r), by rw [h];ring⟩

end CKW
