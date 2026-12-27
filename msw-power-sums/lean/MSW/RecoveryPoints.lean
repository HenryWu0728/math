module

public import MSW.RecoveryPlane

@[expose] public section
noncomputable section
namespace MSW

/-- Ordered affine inverse images. -/
def fiber (a b c : ℕ) (A B C : ℂ) : Set (ℂ × ℂ × ℂ) :=
  {p | p.1^a + p.2.1^a + p.2.2^a = A ∧ p.1^b + p.2.1^b + p.2.2^b = B ∧
    p.1^c + p.2.1^c + p.2.2^c = C}

namespace Recovery

structure Data (a b c : ℕ) (ω : ℂ) : Prop where
  ha : 0<a
  ab : a<b
  bc : b<c
  hw : ω^3=1
  nw : ω≠1
  zeros : ∀ (x y z : ℂ) (_ : x≠0 ∨ y≠0 ∨ z≠0),
    (x^a+y^a+z^a=0 ∧ x^b+y^b+z^b=0 ∧ x^c+y^c+z^c=0) ↔
      (¬ 2 ∣ a*b*c ∧ ((x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0))) ∨
      (¬ 3 ∣ a*b*c ∧ ((x=z*ω ∧ y=z*ω^2) ∨ (x=z*ω^2 ∧ y=z*ω)))

abbrev CoordIdx (a b c : ℕ) := { _i : Fin 3 // ¬ 2 ∣ a*b*c }
abbrev CubeIdx (a b c : ℕ) := { _i : Fin 2 // ¬ 3 ∣ a*b*c }
abbrev Idx (a b c : ℕ) (A B C : ℂ) :=
  (fiber a b c A B C) ⊕ (CoordIdx a b c ⊕ CubeIdx a b c)

def Kind {a b c : ℕ} {A B C : ℂ} (ω : ℂ) (i : Idx a b c A B C) (x y z t : ℂ) : Prop :=
  match i with
  | .inl _ => t ≠ 0
  | .inr (.inl _) => t=0 ∧ ((x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0))
  | .inr (.inr _) => t=0 ∧ ((x=z*ω ∧ y=z*ω^2) ∨ (x=z*ω^2 ∧ y=z*ω))

end Recovery
end MSW
