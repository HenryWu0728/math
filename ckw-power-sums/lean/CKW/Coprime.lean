module

public import CKW.Zeros
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

noncomputable section
namespace CKW
variable {a b c : ℕ}

open MvPolynomial
abbrev P := Poly ℂ

lemma sum_ne (n : ℕ) : powerSum ℂ n ≠ 0 := by
  intro e
  have H := congrArg (eval (fun _ ↦ (1:ℂ))) e
  norm_num [powerSum] at H

lemma eliminate (ab : a < b) {f : P} {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l)
    (ha : f ∣ (X i)^a+X j^a+X l^a) (hb : f ∣ (X i)^b+X j^b+X l^b) :
    degreeOf i f = 0 := by
  let u (m : ℕ) : P := -(X j ^ m + X l ^ m)
  have hd (m : ℕ) : degreeOf i (u m) ≤ 0 := by
    rw [show u m= -(X j^m+X l^m) by rfl,degreeOf_neg]
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · simpa [degreeOf_X_of_ne hij] using degreeOf_pow_le i (X j : P) m
    · simpa [degreeOf_X_of_ne hil] using degreeOf_pow_le i (X l : P) m
  have h1 : f ∣ u a - X i^a := by
    rw [show u a-X i^a= -(X i^a+X j^a+X l^a) by unfold u;ring];exact dvd_neg.mpr ha
  have h2 : f ∣ u b - X i^b := by
    rw [show u b-X i^b= -(X i^b+X j^b+X l^b) by unfold u;ring];exact dvd_neg.mpr hb
  have h : f ∣ u a^b-u b^a := by
    have H := dvd_sub (h1.trans (sub_dvd_pow_sub_pow _ _ b))
      (h2.trans (sub_dvd_pow_sub_pow _ _ a))
    rw [pow_right_comm (X i) a b,sub_sub_sub_cancel_right] at H
    exact H
  have hn : u a^b-u b^a ≠ 0 := by
    intro e
    have E := congrArg (eval (fun _ ↦ (1:ℂ))) (sub_eq_zero.mp e)
    have h' := congrArg (fun z : ℂ ↦ ‖z‖) E
    simp only [u,map_pow,map_neg,map_add,eval_X,one_pow,norm_pow,norm_neg,one_add_one_eq_two,
      Complex.norm_ofNat] at h'
    exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) ab).ne h'.symm
  have H : degreeOf i (u a^b-u b^a) ≤ 0 := by
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_pow_le _ _ _).trans (by rw [Nat.eq_zero_of_le_zero (hd a),mul_zero])
    · exact (degreeOf_pow_le _ _ _).trans (by rw [Nat.eq_zero_of_le_zero (hd b),mul_zero])
  obtain ⟨g,hg⟩ := h
  rw [hg] at hn H
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at H
  omega

theorem coprime (ab : a < b) : IsRelPrime (powerSum ℂ a) (powerSum ℂ b) := by
  intro f ha hb
  have h (i : Fin 3) : degreeOf i f=0 := by
    fin_cases i
    · exact eliminate ab (j:=1) (l:=2) (by decide) (by decide) ha hb
    · exact eliminate ab (j:=0) (l:=2) (by decide) (by decide)
        (by rw [add_comm _ (X 0^a)];exact ha) (by rw [add_comm _ (X 0^b)];exact hb)
    · exact eliminate ab (j:=0) (l:=1) (by decide) (by decide)
        (by rw [add_assoc,add_comm];exact ha) (by rw [add_assoc,add_comm];exact hb)
  have eq : f=C (f.coeff 0) := by
    apply vars_eq_empty_iff_eq_C.mp
    ext i; simp [mem_vars_iff_degreeOf_ne_zero,h]
  have hf := ne_zero_of_dvd_ne_zero (sum_ne a) ha
  have h0 : f.coeff 0 ≠ 0 := by intro e; apply hf;rw [eq,e,map_zero]
  rw [eq]
  exact (isUnit_iff_ne_zero.mpr h0).map C
