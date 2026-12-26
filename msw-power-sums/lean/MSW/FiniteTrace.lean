module

public import MSW.Finite
public import MSW.Point

@[expose] public section

noncomputable section
namespace MSW.Trace
open CKW

/-- Coefficients of the power sums when the first elementary symmetric function is zero.
The entry (i,j) belongs to degree 2i+3j. -/
def coef : ℕ → ℕ → ℕ
  | 0, _ => 3
  | _+1, 0 => 2
  | i+1, j+1 => coef i (j+1) + coef (i+1) j

lemma coef_pos (i j : ℕ) : 0 < coef i j := by
  induction i, j using coef.induct <;> rw [coef] <;> omega

lemma coef_factorial {i j : ℕ} (h : 0 < i+j) :
    coef i j * i.factorial * j.factorial =
      (2*i+3*j) * (i+j-1).factorial := by
  induction i, j using coef.induct with
  | case1 j =>
    cases j with
    | zero => omega
    | succ j =>
      rw [coef, Nat.factorial_succ]
      simp only [Nat.factorial_zero, Nat.zero_add, Nat.add_sub_cancel]
      ring
  | case2 i =>
    rw [coef, Nat.factorial_succ]
    simp only [Nat.succ_eq_add_one, Nat.factorial_zero, Nat.add_zero, Nat.add_sub_cancel]
    ring
  | case3 i j hi hj =>
    have h₁ := hi (by omega)
    have h₂ := hj (by omega)
    rw [show i+(j+1)-1 = i+j by omega] at h₁
    rw [show (i+1)+j-1 = i+j by omega] at h₂
    simp only [Nat.succ_eq_add_one]
    rw [coef, show (i+1)+(j+1)-1 = i+j+1 by omega, Nat.factorial_succ (i+j)]
    rw [Nat.factorial_succ j] at h₁
    rw [Nat.factorial_succ i] at h₂
    rw [Nat.factorial_succ i, Nat.factorial_succ j]
    linear_combination (i+1)*h₁ + (j+1)*h₂

lemma coef_one (j : ℕ) : coef 1 j = 2+3*j := by
  induction j with
  | zero => rw [coef]
  | succ j ih =>
    rw [coef, coef, ih]
    omega

lemma coef_two (j : ℕ) : 2 * coef 2 j = (4+3*j)*(j+1) := by
  induction j with
  | zero => rw [coef]
  | succ j ih =>
    rw [coef, coef_one]
    linear_combination ih

private lemma evenFactorial {j m : ℕ} (h : j+2 ≤ m) :
    2 * j.factorial ∣ m.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial h)
  rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
  apply mul_dvd_mul_right
  rcases Nat.even_or_odd (j+1) with he|ho
  · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp he) _
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp ho.add_one) _

/-- The quotient by the first coefficient has denominator dividing i!/2^l.
This coarse bound suffices by the strict factorial valuation inequality. -/
lemma leading_dvd {i j l k q : ℕ} (hl : l = 1 ∨ l = 2) (hq : 0 < q)
    (hi : i = l+3*q) (hk : k = j+2*q) :
    2^l * coef l k ∣ coef i j * i.factorial := by
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.factorial_pos j)
  rw [coef_factorial (by omega), show 2*i+3*j = 2*l+3*k by omega]
  rcases hl with rfl|rfl
  · rw [coef_one]
    have h := evenFactorial (j:=j) (m:=i+j-1) (by omega)
    convert mul_dvd_mul_left (2+3*k) h using 1
    ring
  · have h := evenFactorial (j:=j) (m:=k) (by omega)
    have hh := mul_dvd_mul_left (k+1) h
    rw [← Nat.factorial_succ] at hh
    have hf := hh.trans (Nat.factorial_dvd_factorial (show k+1 ≤ i+j-1 by omega))
    have he := coef_two k
    have heq : 2^2*coef 2 k*j.factorial = (4+3*k)*((k+1)*(2*j.factorial)) := by
      linear_combination 2*j.factorial*he
    rw [heq]
    exact mul_dvd_mul_left _ hf


variable {F : Type*} [Field F]

def lag (f : ℕ → F) : ℕ → F
  | 0 => 0
  | i+1 => f i

lemma sumLag (f : ℕ → F) (B : ℕ) (hf : f B = 0) :
    ∑ i ∈ Finset.range (B+1), lag f i = ∑ i ∈ Finset.range (B+1), f i := by
  rw [Finset.sum_range_succ',Finset.sum_range_succ f,hf]
  simp [lag]

def term (u v : F) (n i j : ℕ) : F :=
  if 2*i+3*j = n then (coef i j:F) * u^i * v^j else 0

def trace (u v : F) (B n : ℕ) : F :=
  ∑ i ∈ Finset.range (B+1), ∑ j ∈ Finset.range (B+1), term u v n i j

lemma termStep (u v : F) (n i j : ℕ) :
    term u v (n+4) i j =
      u * lag (fun k => term u v (n+2) k j) i +
      v * lag (fun k => term u v (n+1) i k) j := by
  cases i <;> cases j <;> simp only [lag,term]
  · simp
  · rw [mul_zero, zero_add,coef,coef]
    split_ifs <;> first | omega | ring
  · rw [mul_zero, add_zero,coef]
    rename_i i
    cases i <;> rw [coef] <;> split_ifs <;> first | contradiction | omega | ring
  · rw [coef, Nat.cast_add]
    split_ifs <;> first | omega | ring

lemma traceStep (u v : F) {B n : ℕ} (hn : n+4 ≤ B) :
    trace u v B (n+4) = u*trace u v B (n+2)+v*trace u v B (n+1) := by
  unfold trace
  simp only [termStep u v n, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  · rw [Finset.sum_comm,Finset.sum_comm (f:=term u v (n+2))]
    apply Finset.sum_congr rfl
    intro j _
    exact sumLag (fun k => term u v (n+2) k j) _ (ite_eq_right (by omega))
  · apply Finset.sum_congr rfl
    intro i _
    exact sumLag (fun k => term u v (n+1) i k) _ (ite_eq_right (by omega))

lemma traceOne (u v : F) (B : ℕ) : trace u v B 1 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (by omega)

lemma traceSmall (u v : F) {B n i j : ℕ} (hn : 2*i+3*j=n) (hs : n ≤ 3) (hb : n ≤ B) :
    trace u v B n = (coef i j:F) * u^i * v^j := by
  unfold trace
  rw [Finset.sum_eq_single_of_mem i (by simp; omega)]
  · rw [Finset.sum_eq_single_of_mem j (by simp; omega),term,ite_eq_left hn]
    intro j' _ _
    exact ite_eq_right (by omega)
  · intro i' _ _
    apply Finset.sum_eq_zero
    intro j' _
    exact ite_eq_right (by omega)

lemma traceIdentity {x y : F} (s : x+y+1=0) {B n : ℕ} (hp : 0 < n) (hb : n ≤ B) :
    trace (-(x*y+x+y)) (x*y) B n = S x y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he : y = -1-x := by linear_combination s
    match n with
    | 0 => omega
    | 1 =>
      rw [traceOne]
      simp only [S,pow_one]
      linear_combination -s
    | 2 =>
      rw [traceSmall (i:=1) (j:=0) _ _ (by decide) (by decide) hb,coef,he]
      unfold S; push_cast; ring
    | 3 =>
      rw [traceSmall (i:=0) (j:=1) _ _ (by decide) (by decide) hb,coef,he]
      unfold S; push_cast; ring
    | n+4 =>
      rw [traceStep _ _ hb, ih (n+2) (by omega) (by omega) (by omega),
        ih (n+1) (by omega) (by omega) (by omega)]
      simp only [S, pow_add]
      linear_combination -(1+x^(n+3)+y^(n+3))*s

def indices (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter fun r => 2*r.1+3*r.2=n

lemma inIndices {i j n : ℕ} : (i,j) ∈ indices n ↔ 2*i+3*j=n := by
  simp only [indices,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

lemma traceIndices (u v : F) (n : ℕ) :
    trace u v n n = ∑ r ∈ indices n, (coef r.1 r.2:F) * u^r.1 * v^r.2 := by
  rw [indices,Finset.sum_filter,Finset.sum_product]
  rfl

def Relation (n : ℕ) (K : ℚ) : Prop :=
  (∑ r ∈ indices n, (coef r.1 r.2:ℚ) * (-K)^(r.1/3)) = 0

variable {i j l k n : ℕ} {K : ℚ}

lemma exponents (hl : l ≤ 2) (he : 2*l+3*k=n) (hm : (i,j) ∈ indices n) :
    i = l+3*(i/3) ∧ k = j+2*(i/3) := by
  rw [inIndices] at hm
  omega

lemma relationPos (hl : l ≤ 2) (he : 2*l+3*k=n) (h : Relation n K) : 0 < K := by
  by_contra! hk
  unfold Relation at h
  have hp : 0 < (∑ r ∈ indices n, (coef r.1 r.2:ℚ) * (-K)^(r.1/3)) := by
    apply Finset.sum_pos'
    · intro r _
      exact mul_nonneg (by positivity) (pow_nonneg (neg_nonneg.mpr hk) _)
    · refine ⟨(l,k),inIndices.mpr he,?_⟩
      simp only [show l/3=0 by omega,pow_zero,mul_one]
      exact_mod_cast coef_pos l k
  exact hp.ne' h

lemma makeRelation [CharZero F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : x*y+x+y ≠ 0) (hs : x+y+1=0)
    (hK : (K:F) = (x*y+x+y)^3/(x*y)^2) (hn : S x y n = 0) (np : 0 < n)
    (hl : l ≤ 2) (he : 2*l+3*k=n) : Relation n K := by
  unfold Relation
  apply Rat.cast_injective (α:=F)
  rw [Rat.cast_sum, Rat.cast_zero]
  let u := -(x*y+x+y)
  let v := x*y
  have hv : v ≠ 0 := mul_ne_zero hx hy
  have hu : u ≠ 0 := neg_ne_zero.mpr ht
  have hr : (-K:F) * v^2 = u^3 := by
    unfold u v
    rw [hK]
    field_simp
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero l hu) (pow_ne_zero k hv))
  rw [zero_mul,Finset.sum_mul, ← hn, ← traceIdentity hs np (le_refl n), traceIndices]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hm
  obtain ⟨hi,hk⟩ := exponents hl he hm
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_neg]
  change (coef i j:F)*(-K:F)^(i/3)*(u^l*v^k) = (coef i j:F)*u^i*v^j
  rw [hk,pow_add v,pow_mul v]
  conv_rhs => arg 1; arg 2; rw [hi,pow_add,pow_mul]
  rw [← hr, mul_pow]
  ring

end MSW.Trace
