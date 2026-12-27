module

public import MSW.RecoverySum
public import MSW.PlaneQuotient
public import MSW.Stabilize

@[expose] public section
noncomputable section
namespace MSW
open MvPolynomial Recovery

/-- Stabilization at step k means equality of the two consecutive
ideal quotients by powers of the homogenizing variable. -/
def stable (I : Ideal P4) (k : ℕ) : Prop :=
  I.colon {(X 3)^k} = I.colon {(X 3)^(k+1)}

/-- The saturated ideal in Theorem 7.2. -/
def torusIdeal (a b c : ℕ) (A B C : ℂ) : Ideal P4 :=
  saturate (homogeneousIdeal a b c A B C) (X 0 * X 1 * X 2)

/-- One open set works for both theorems. The additive equality controls
the subtraction in the degree formula and the equivalences test every k. -/
theorem section_seven {a b c : ℕ} {ω : ℂ} (d : Data a b c ω) :
    Generically fun A B C =>
      (fiber a b c A B C).Finite ∧
      a*b*c = (fiber a b c A B C).ncard + coordinateLoss a b c + 2 * mu a b c ∧
      (∀ k, stable (torusIdeal a b c A B C) k ↔ cubeIndex a b c ≤ k) ∧
      (∀ k, stable (homogeneousIdeal a b c A B C) k ↔ globalIndex a b c ≤ k) := by
  refine (general d.ha d.ab d.bc).mono ?_
  intro A B C g
  have fa := form_hom a A
  have fb := form_hom b B
  have fc := form_hom c C
  obtain ⟨reg,fin,rank⟩ := bezout d.ha (d.ha.trans d.ab) ((d.ha.trans d.ab).trans d.bc)
    fa fb fc H_hom (no_center d g)
  obtain ⟨hf,count,idx⟩ := on_plane d g (plane a b c A B C)
  refine ⟨hf,rank.symm.trans count,?_,?_⟩
  · intro k
    have xyz : IsHomogeneous (X 0 * X 1 * X 2 : P4) 3 :=
      ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)
    have h := stabilize_slice fa fb fc H_hom (isHomogeneous_X ℂ 3) xyz reg k
    dsimp only at h
    rw [map_mul,map_mul] at h
    exact h.trans (idx true k)
  · intro k
    have h := stabilize_slice fa fb fc H_hom (isHomogeneous_X ℂ 3)
      (isHomogeneous_one _ _) reg k
    dsimp only at h
    rw [saturate_one,map_one] at h
    exact h.trans (idx false k)

theorem least_stable {I : Ideal P4} {n : ℕ} (h : ∀ k, stable I k ↔ n ≤ k) :
    IsLeast {k : ℕ | stable I k} n :=
  ⟨(h n).mpr le_rfl,fun k hk => (h k).mp hk⟩

end MSW
