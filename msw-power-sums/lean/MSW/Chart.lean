module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section
noncomputable section
namespace MSW

/-- Equations and universal property of the local algebra in the chart Z=1. -/
structure Chart (a b c : ℕ) (A B C x₀ y₀ : ℂ)
    {R : Type} [CommRing R] [Algebra ℂ R] (x y t : R) : Prop where
  nx : IsNilpotent (x - algebraMap ℂ R x₀)
  ny : IsNilpotent (y - algebraMap ℂ R y₀)
  nt : IsNilpotent t
  ea : x^a + y^a + 1 = algebraMap ℂ R A * t^a
  eb : x^b + y^b + 1 = algebraMap ℂ R B * t^b
  ec : x^c + y^c + 1 = algebraMap ℂ R C * t^c
  gen : Algebra.adjoin ℂ ({x,y,t} : Set R) = ⊤
  lift : ∀ {S : Type} [CommRing S] [Algebra ℂ S] (u v w : S),
    IsNilpotent (u - algebraMap ℂ S x₀) →
    IsNilpotent (v - algebraMap ℂ S y₀) → IsNilpotent w →
    u^a + v^a + 1 = algebraMap ℂ S A * w^a →
    u^b + v^b + 1 = algebraMap ℂ S B * w^b →
    u^c + v^c + 1 = algebraMap ℂ S C * w^c →
    ∃ f : R →ₐ[ℂ] S, f x = u ∧ f y = v ∧ f t = w

/-- Contribution of a cube-root point to the degree correction. -/
def mu (a b c : ℕ) : ℕ :=
  if 3 ∣ a*b*c then 0 else
  if a%3=b%3 ∧ b%3=c%3 then 2*a else
  if b%3=c%3 then min b (2*a) else a

/-- Index after removing points with a zero coordinate. -/
def cubeIndex (a b c : ℕ) : ℕ :=
  if 3 ∣ a*b*c then 0 else
  if a%3=b%3 ∧ b%3=c%3 then a else
  if b%3=c%3 then min b (2*a) else a

end MSW
