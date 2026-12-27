module

public import MSW.SignedReduction

@[expose] public section

/-! # Sharpness for integer indices via the cubic X³ + X − 1 -/

noncomputable section
namespace MSW

private theorem vieta_example :
    ∃ x y z : ℂ, x+y+z = 0 ∧ x*y+y*z+z*x = 1 ∧ x*y*z = 1 := by
  open Polynomial in
    have hd : 0 < ((X^3+X-C 1 : ℂ[X]).degree) := by
      apply natDegree_pos_iff_degree_pos.mp
      rw [natDegree_sub_C,natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
      decide
    obtain ⟨x,hx⟩ := Complex.exists_root hd
    rw [IsRoot.def] at hx
    simp only [eval_sub,eval_add,eval_pow,eval_X,eval_C] at hx
    obtain ⟨d,h⟩ := IsAlgClosed.exists_pow_nat_eq (-3*x^2-4) (show 0<2 by decide)
    refine ⟨x,(-x+d)/2,(-x-d)/2,?_,?_,?_⟩
    · ring
    · linear_combination -h/4
    · linear_combination hx - x*h/4

private theorem no_double (u v : ℂ) (hu : u^3+u-1=0) (hv : v^3+v-1=0)
    (e : v = -2*u) : False := by
  rw [e] at hv
  have h : u = 3/2 := by linear_combination (8*hu+hv)/6
  rw [h] at hu
  norm_num at hu

private theorem eleventh (u : ℂ) (h : u^3+u-1=0) : u^11 = -2+5*u-3*u^2 := by
  linear_combination (u^8-u^6+u^5+u^4-2*u^3+3*u-2)*h

/-- The three roots of the cubic are distinct and nonzero. Their power sums
vanish at 1 and 11, and at least one coordinate ratio has infinite order. -/
theorem sharp_example :
    ∃ x y z : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x^3+x-1=0 ∧ y^3+y-1=0 ∧ z^3+z-1=0 ∧
      ((¬ ∃ n : ℕ, 0<n ∧ (x/y)^n=1) ∨
      (¬ ∃ n : ℕ, 0<n ∧ (y/z)^n=1) ∨ (¬ ∃ n : ℕ, 0<n ∧ (x/z)^n=1)) ∧
      x+y+z=0 ∧ x^11+y^11+z^11=0 := by
  obtain ⟨x,y,z,s,t,p⟩ := vieta_example
  have fx : x^3+x-1=0 := by linear_combination x^2*s-x*t+p
  have fy : y^3+y-1=0 := by linear_combination y^2*s-y*t+p
  have fz : z^3+z-1=0 := by linear_combination z^2*s-z*t+p
  have hx : x ≠ 0 := by intro h; rw [h] at fx; norm_num at fx
  have hy : y ≠ 0 := by intro h; rw [h] at fy; norm_num at fy
  have hz : z ≠ 0 := by intro h; rw [h] at fz; norm_num at fz
  have xy : x ≠ y := fun e ↦ no_double x z fx fz (by linear_combination s+e)
  have xz : x ≠ z := fun e ↦ no_double x y fx fy (by linear_combination s+e)
  have yz : y ≠ z := fun e ↦ no_double y x fy fx (by linear_combination s+e)
  refine ⟨x,y,z,hx,hy,hz,xy,xz,yz,fx,fy,fz,?_,s,?_⟩
  · apply Or.inr
    by_cases h : ∃ n : ℕ, 0<n ∧ (y/z)^n=1
    · right
      rintro ⟨m,hm,em⟩
      obtain ⟨n,hn,en⟩ := h
      have tor : Torsion (x/z) (y/z) := ⟨m*n,Nat.mul_pos hm hn,
        by rw [pow_mul,em,one_pow],by rw [Nat.mul_comm,pow_mul,en,one_pow]⟩
      have e : S (x/z) (y/z) 1 = 0 := by
        rw [S,pow_one,pow_one]
        field_simp
        linear_combination s
      have eq := equilateral tor e
      rw [pow_one,div_pow,div_eq_iff (pow_ne_zero _ hz),one_mul] at eq
      exact xz (by linear_combination fx-fz-eq)
    · exact Or.inl h
  · rw [eleventh x fx,eleventh y fy,eleventh z fz]
    linear_combination (5-3*(x+y+z))*s+6*t

variable (pos : ∀ {a b c : ℕ}, CKW.Degrees a b c → NoExceptions a b c)
    (neg : ∀ {a b c : ℕ}, 0<a → 0<b → b<c → (a.gcd b).gcd c=1 →
      ∀ {x y : ℂ}, x≠0 → y≠0 → ¬ Torsion x y →
      S x⁻¹ y⁻¹ a = 0 → S x y b = 0 → S x y c = 0 → False)
include pos neg

/-- The set of all integer zero indices for this example is exactly {1, 11}. -/
theorem signed_sharp :
    ∃ x y z : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x^3+x-1=0 ∧ y^3+y-1=0 ∧ z^3+z-1=0 ∧
      ((¬ ∃ n : ℕ, 0<n ∧ (x/y)^n=1) ∨
      (¬ ∃ n : ℕ, 0<n ∧ (y/z)^n=1) ∨ (¬ ∃ n : ℕ, 0<n ∧ (x/z)^n=1)) ∧
      {n : ℤ | x^n+y^n+z^n=0} = {1,11} := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz,fx,fy,fz,nt,h1,h11⟩ := sharp_example
  refine ⟨x,y,z,hx,hy,hz,xy,xz,yz,fx,fy,fz,nt,?_⟩
  have hf : ({1,11} : Set ℤ).Finite := (Set.finite_singleton _).insert _
  symm
  apply hf.eq_of_subset_of_encard_le
  · apply Set.pair_subset_iff.mpr
    constructor
    · simpa using h1
    · change x^((11:ℕ):ℤ)+y^((11:ℕ):ℤ)+z^((11:ℕ):ℤ)=0
      simpa only [zpow_natCast] using h11
  · rw [Set.encard_pair (by decide : (1:ℤ) ≠ 11)]
    exact signed_bound pos neg hx hy hz nt

end MSW
