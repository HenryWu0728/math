module

public import CKW.Bound

@[expose] public section
noncomputable section
namespace CKW.Profile
open scoped NNReal
open IsLocalRing

/-- Ring of integers and residue field of the algebraic closure of ℚ₃. -/
abbrev O := (Valued.v (R:=K₃) (Γ₀:=ℝ≥0)).valuationSubring
abbrev F := ResidueField O
abbrev rd : O →+* F := residue O

theorem rd_zero (x : O) : rd x = 0 ↔ ‖(x : K₃)‖₊ < 1 :=
  (residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff _ _)

theorem rd_ne (x : O) : rd x ≠ 0 ↔ ‖(x : K₃)‖₊ = 1 := by
  rw [Ne,rd_zero,not_lt]
  exact ⟨fun h => le_antisymm x.property h,fun h => h.ge⟩

instance : CharP F 3 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
  rw [← map_natCast rd,rd_zero]
  change Valued.v (O.subtype (↑(3:ℕ))) < 1
  rw [map_natCast,PadicAlgCl.valuation_p]
  norm_num

end CKW.Profile
