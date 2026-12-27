module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.CharP.Defs

@[expose] public section

noncomputable section
namespace MSW
open Polynomial
variable {F : Type*} [Field F]

/-- The affine tangent space of `1 + X^j + Y^j = 0` at a point `(x,y)` of the curve.
The two partial derivatives are computed by fixing one variable at a time. -/
def tangent (j : ℕ) (x y : F) : Set (F × F) :=
  {p | eval x (derivative (1 + X^j + C (y^j))) * (p.1-x) +
       eval y (derivative (1 + C (x^j) + X^j)) * (p.2-y) = 0}

theorem tangent_eq (j : ℕ) (x y : F) :
    tangent j x y =
      {p : F × F | (j:F)*x^(j-1)*(p.1-x) + (j:F)*y^(j-1)*(p.2-y) = 0} := by
  simp only [tangent,derivative_add,derivative_one,derivative_C,derivative_X_pow,
    zero_add,add_zero,eval_mul,eval_C,eval_pow,eval_X]

/-- In characteristic three, every degree prime to three gives the same
tangent line at the common point `(1,1)`. -/
theorem tangent_one [CharP F 3] {j : ℕ} (hj : ¬3∣j) :
    tangent j (1:F) 1 = {p : F × F | p.1 + p.2 = 2} := by
  have hn : (j:F) ≠ 0 := mt (CharP.cast_eq_zero_iff F 3 j).mp hj
  rw [tangent_eq]
  ext p
  simp only [Set.mem_ofPred_eq,one_pow,mul_one,←mul_add,mul_eq_zero,or_iff_right hn,
    sub_add_sub_comm,one_add_one_eq_two,sub_eq_zero]

end MSW
