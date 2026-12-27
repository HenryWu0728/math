module

public import MSW.CoordJets
public import MSW.CoordUpper

@[expose] public section

/-!
# Local length and stabilization at [−1:0:1]

For the lower bound we build a test algebra of jets in y,t of orders
strictly below a+b−1. In this algebra the displacement of x from −1
has square zero, so the equation at c can be solved by a linear formula.
The remaining two equations cost at most the dimensions counted in
`Coord.dimension`. Together with the circular walk this gives a basis
and the exact nilpotency index.
-/
noncomputable section
namespace MSW

variable {a b c : ℕ} {A B C : ℂ}
  {R : Type} [CommRing R] [Algebra ℂ R] {x y t : R}

namespace Coord
open MvPolynomial Module

private def diff (j : ℕ) (A : ℂ) : P := X true ^ j - algebraMap ℂ P A * X false ^ j

private theorem var_mem (i : Bool) : (X i : P) ∈ vars :=
  Ideal.subset_span (Set.mem_range_self i)

private theorem diff_mem (j : ℕ) (A : ℂ) : diff j A ∈ vars^j :=
  Ideal.sub_mem _ (Ideal.pow_mem_pow (var_mem _) _)
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (var_mem _) _))

omit [Algebra ℂ R] in
private theorem linpow (d : R) (hd : d^2=0) (n : ℕ) :
    (1+d)^n = 1 + (n : R)*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (n : R)*hd

private theorem lifted {Q : Type} [CommRing Q] [Algebra ℂ Q] (q : P →ₐ[ℂ] Q)
    (d : P) (hd : q d ^ 2 = 0) {n : ℕ} {D : ℂ} (ho : Odd n)
    (he : q (diff n D - (n:P)*d) = 0) :
    (-(1+q d))^n + (q (X true))^n + 1 =
      algebraMap ℂ Q D * (q (X false))^n := by
  rw [ho.neg_pow,linpow _ hd]
  rw [diff,map_sub,map_sub,map_pow,map_mul,map_pow,q.commutes,map_mul,map_natCast] at he
  linear_combination he

private theorem lower [Module.Finite ℂ R] (ha : 0<a) (hab : a<b) (hbc : b<c)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (D : Chart a b c A B C (-1) 0 x y t) :
    a*b ≤ finrank ℂ R := by
  let d := algebraMap ℂ P (c:ℂ)⁻¹ * diff c C
  let F := diff a A - (a:P)*d
  let G := diff b B - (b:P)*d
  have hd : d ∈ vars^c := Ideal.mul_mem_left _ _ (diff_mem _ _)
  have hF : F ∈ vars^a :=
    Ideal.sub_mem _ (diff_mem _ _) (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega : a≤c) hd))
  have hG : G ∈ vars^b :=
    Ideal.sub_mem _ (diff_mem _ _) (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hbc.le hd))
  let I := vars^(a+b-1) ⊔ Ideal.span {F,G}
  let q := Ideal.Quotient.mkₐ ℂ I
  have hq (p : P) : q p = 0 ↔ p ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have large : vars^(a+b-1) ≤ I := le_sup_left
  have nil (i : Bool) : IsNilpotent (q (X i)) := by
    refine ⟨a+b-1,?_⟩
    rw [← map_pow,hq]
    exact large (Ideal.pow_mem_pow (var_mem _) _)
  have sq : q d ^ 2 = 0 := by
    rw [← map_pow,hq,pow_two]
    apply large
    apply Ideal.pow_le_pow_right (show a+b-1 ≤ c+c by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul hd hd
  have ec : q (diff c C - (c:P)*d) = 0 := by
    have hc : (c:ℂ) ≠ 0 := by exact_mod_cast (show c≠0 by omega)
    have h1 : (c:P)*algebraMap ℂ P (c:ℂ)⁻¹ = 1 := by
      rw [← map_natCast (algebraMap ℂ P), ← map_mul,mul_inv_cancel₀ hc,map_one]
    simp only [d,← mul_assoc,h1,one_mul,sub_self,map_zero]
  have ea : q F = 0 := (hq _).mpr (le_sup_right (a:=vars^(a+b-1))
    (b:=Ideal.span {F,G}) (Ideal.subset_span (by simp)))
  have eb : q G = 0 := (hq _).mpr (le_sup_right (a:=vars^(a+b-1))
    (b:=Ideal.span {F,G}) (Ideal.subset_span (by simp)))
  have nx : IsNilpotent (-(1+q d) - algebraMap ℂ (P ⧸ I) (-1)) := by
    rw [map_neg,map_one,show -(1+q d)- -1 = -q d by ring]
    exact IsNilpotent.neg ⟨2,sq⟩
  obtain ⟨f,_,fy,ft⟩ := D.lift _ _ _ nx (by simpa only [map_zero,sub_zero] using nil true)
    (nil false) (lifted q d sq oa ea) (lifted q d sq ob eb) (lifted q d sq oc ec)
  let e : P →ₐ[ℂ] R := aeval (fun i => if i then y else t)
  have comp : f.comp e = q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    unfold e
    rw [aeval_X]
    cases i
    · exact ft
    · exact fy
  apply dimension e ha hab hF hG
  intro p hp
  rw [← show q p = 0 ↔ p ∈ vars^(a+b-1) ⊔ Ideal.span {F,G} from hq p,← comp,
      AlgHom.comp_apply,hp,map_zero]

end Coord

/-- Contribution of one coordinate point at infinity in Theorems 7.1 and 7.2. -/
theorem coordinate_chart [Module.Finite ℂ R]
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (oa : Odd a) (ob : Odd b) (oc : Odd c)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A^(b/a.gcd b) ≠ B^(a/a.gcd b))
    (f : R →ₐ[ℂ] ℂ) (h : ∀ x, f x ≠ 0 → IsUnit x)
    (fx : f x = -1) (fy : f y = 0) (ft : f t = 0)
    (D : Chart a b c A B C (-1) 0 x y t) :
    Module.finrank ℂ R = a*b ∧ (∀ k : ℕ, t^k = 0 ↔ a+b-a.gcd b ≤ k) :=
  Coord.chart_upper ha hab hbc oa ob oc hA hB hAB f h fx fy ft D
    (Coord.lower ha hab hbc oa ob oc D)

end MSW
