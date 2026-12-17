module

public import CKW.Roots

@[expose] public section

noncomputable section
namespace CKW
namespace Sharp
open IsUltrametricDist

section
variable {R : Type*} [CommRing R]

lemma cube_gain {x : R} (h : (3:R) ∣ (x-1)^2) (s : ℕ) :
    (3:R)^s*(x-1) ∣ x^(3^s)-1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    let y := x^(3^s)
    have hy : (3:R) ∣ (y-1)^2 := by
      have hd : x-1 ∣ y-1 := (dvd_mul_left _ _).trans ih
      exact h.trans (pow_dvd_pow_of_dvd hd _)
    rw [pow_succ (3:ℕ),pow_mul,pow_succ (3:R),mul_right_comm]
    change _ ∣ y^3-1
    rw [show y^3-1=(y-1)*((y-1)^2+3*y) by ring]
    exact mul_dvd_mul ih (dvd_add hy (dvd_mul_right _ _))

lemma sixth_div {x y : R} (h : S x y 6=0) (hx : (3:R) ∣ (x^3-1)^2)
    (hy : (3:R) ∣ (y^3-1)^2) (hxy : (3:R) ∣ ((x*y)^3-1)) (s : ℕ) (hs : 0<s) :
    (3:R)^(s+1) ∣ S x y (3*(2+3^s)) := by
  let X := x^3
  let Y := y^3
  let U := X^(3^s)
  let V := Y^(3^s)
  have h6 : 1+X^2+Y^2=0 := by unfold X Y;rw [← pow_mul,← pow_mul];exact h
  have prod : (3:R)^(s+1) ∣ U*V-1 := by
    rw [mul_pow] at hxy
    unfold U V
    rw [← mul_pow,pow_succ]
    exact (mul_dvd_mul_left _ hxy).trans (cube_gain (dvd_pow hxy (by decide)) s)
  have cross : (3:R)^(s+1) ∣ (U-1)*(V-1) := by
    have hu := (dvd_mul_right _ _).trans (cube_gain hx s)
    have hv := (dvd_mul_right _ _).trans (cube_gain hy s)
    exact (pow_dvd_pow 3 (show s+1 ≤ s+s by omega)).trans (by rw [pow_add];exact mul_dvd_mul hu hv)
  have aux (z : R) (hz : (3:R) ∣ (z-1)^2) :
      (3:R)^(s+1) ∣ (z^2-1)*(z^(3^s)-1) := by
    obtain ⟨u,hu⟩ := cube_gain hz s
    rw [hu,show (z^2-1)*(3^s*(z-1)*u) = 3^s*(z-1)^2*((z+1)*u) by ring,pow_succ]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hz) _
  rw [S,pow_mul,pow_mul,pow_add (x^3),pow_add (y^3)]
  change (3:R)^(s+1) ∣ 1+X^2*U+Y^2*V
  rw [show 1+X^2*U+Y^2*V=(U*V-1)-(U-1)*(V-1)+(X^2-1)*(U-1)+(Y^2-1)*(V-1)
    by linear_combination h6]
  exact dvd_add (dvd_add (dvd_sub prod cross) (aux X hx)) (aux Y hy)
end
