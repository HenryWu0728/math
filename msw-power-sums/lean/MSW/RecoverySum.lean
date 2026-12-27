module

public import MSW.Account
public import MSW.ProductIndex
public import MSW.Enumerate
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
namespace MSW

/-- Total length at the coordinate points. -/
def coordinateLoss (a b c : ℕ) : ℕ := if 2 ∣ a*b*c then 0 else 3*a*b

/-- Stabilization index without saturation by XYZ. -/
def globalIndex (a b c : ℕ) : ℕ :=
  if 2 ∣ a*b*c then cubeIndex a b c else a+b-a.gcd b

namespace Recovery
variable {a b c : ℕ} {A B C ω : ℂ}

theorem total [Fintype (fiber a b c A B C)] :
    ∑ i : Idx a b c A B C, weight i =
      Fintype.card (fiber a b c A B C) + coordinateLoss a b c + 2 * mu a b c := by
  have h₁ : Fintype.card (CoordIdx a b c) * (a*b) = coordinateLoss a b c := by
    unfold CoordIdx coordinateLoss
    rw [Fintype.card_subtype]
    by_cases h : 2 ∣ a*b*c <;> simp [h]
    ring
  have h₂ : Fintype.card (CubeIdx a b c) * mu a b c = 2 * mu a b c := by
    unfold CubeIdx
    rw [Fintype.card_subtype]
    by_cases h : 3 ∣ a*b*c <;> simp [h,mu]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [weight,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,h₁,h₂,add_assoc]

theorem max_order (d : Data a b c ω) (sat : Bool) (k : ℕ) :
    (∀ i : Idx a b c A B C, bound i sat ≤ k) ↔
      (if sat then cubeIndex a b c else globalIndex a b c) ≤ k := by
  have le : cubeIndex a b c ≤ a+b-a.gcd b := by
    have h := Nat.gcd_le_left b d.ha
    have := d.ab
    unfold cubeIndex
    split_ifs <;> omega
  constructor
  · intro all
    have hc : cubeIndex a b c ≤ k := by
      by_cases h : 3 ∣ a*b*c
      · simp [cubeIndex,h]
      exact all (.inr (.inr ⟨0,h⟩))
    cases sat
    · by_cases h : 2 ∣ a*b*c
      · simpa [globalIndex,h] using hc
      simpa [globalIndex,h,bound] using all (.inr (.inl ⟨0,h⟩))
    exact hc
  · intro h i
    rcases i with i|i|i
    · exact Nat.zero_le _
    · cases sat
      · simpa [globalIndex,i.property,bound] using h
      exact Nat.zero_le _
    · change cubeIndex a b c ≤ k
      unfold globalIndex at h
      split_ifs at h <;> omega

theorem primitive_cube : ∃ w : ℂ, w^3=1 ∧ w≠1 := by
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (n:=2) (by decide)
  let w := (u-1)/2
  have p : w^2+w+1=0 := by unfold w; linear_combination h / 4
  exact ⟨w,by linear_combination (w-1)*p,by intro e; rw [e] at p; norm_num at p⟩


/-- Count the points and test every power of the homogenizing variable
on the same slice. The degree identity is additive to avoid truncated
subtraction on natural numbers. -/
theorem on_plane {R : Type} [CommRing R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    {x y z t : R} (d : Data a b c ω) (g : General a b c A B C)
    (p : Plane a b c A B C x y z t) :
    (fiber a b c A B C).Finite ∧
    Module.finrank ℂ R = (fiber a b c A B C).ncard + coordinateLoss a b c + 2 * mu a b c ∧
    ∀ (sat : Bool) (k : ℕ),
      (∀ r : R, (∃ n : ℕ, r*t^(k+1)*(if sat then x*y*z else 1)^n=0) →
        ∃ n : ℕ, r*t^k*(if sat then x*y*z else 1)^n=0) ↔
        (if sat then cubeIndex a b c else globalIndex a b c) ≤ k := by
  classical
  obtain ⟨e,he⟩ := enumerate d g p
  have fi : Finite (Idx a b c A B C) := Finite.of_equiv _ e.symm
  have ff : (fiber a b c A B C).Finite :=
    Finite.of_injective (fun r => (Sum.inl r : Idx a b c A B C)) Sum.inl_injective
  let _ := ff.fintype
  refine ⟨ff,decompose e ?_⟩
  intro L _ _ _ q f fac hf bij
  have local_data (i : Idx a b c A B C) := account d g (p.window (fac i)) (i:=i)
    (by simp only [hf]; exact he i)
  constructor
  · rw [product_rank q bij,Finset.sum_congr rfl (fun i _ => (local_data i).1), total]
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  · intro sat k
    rw [product_index q f fac bij, ← max_order (A:=A) (B:=B) (C:=C) d sat k]
    apply forall_congr'
    intro i
    simpa only [apply_ite (q i),map_mul,map_one] using (local_data i).2 sat k

end Recovery
end MSW
