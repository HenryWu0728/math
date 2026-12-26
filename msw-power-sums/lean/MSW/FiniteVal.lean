module

public import MSW.FiniteTrace

@[expose] public section

noncomputable section
namespace MSW.Trace
open CKW MSW.Finite IsUltrametricDist

variable {p : ℕ} [hp : Fact p.Prime] {i j l k n q m : ℕ} {K : ℚ}

private lemma normDvd {a b : ℕ} (h : a ∣ b) :
    ‖(b:PadicAlgCl p)‖ ≤ ‖(a:PadicAlgCl p)‖ := by
  obtain ⟨u,rfl⟩ := h
  rw [Nat.cast_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)

private lemma normLess (h : ¬ p^m ∣ i) :
    ((p:ℝ)⁻¹)^m < ‖(i:PadicAlgCl p)‖ := by
  by_contra! hle
  have hd := intDvd (n:=i) (p:=p) (k:=m) (by simpa using hle)
  exact h (by exact_mod_cast hd)

private lemma normPow (h : p^m ∣ i) :
    ‖(i:PadicAlgCl p)‖ ≤ ((p:ℝ)⁻¹)^m := by
  simpa only [Nat.cast_pow, norm_pow, primeNorm] using normDvd (p:=p) h

private lemma factorialLower (hi : 0 < i) (hle : i ≤ (p-1)*m) :
    ((p:ℝ)⁻¹)^m < ‖(i.factorial:PadicAlgCl p)‖ := by
  apply normLess
  intro hd
  have hf := Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,Nat.factorial_pos i⟩
  have hh := Nat.mul_le_mul_left (p-1) (hf.le_multiplicity_of_pow_dvd hd)
  exact (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hi.ne').not_ge (hle.trans hh)

private lemma factorialBound (hl : l = 1 ∨ l = 2) (hq : 0 < q)
    (hi : i = l + 3*q) (hd : ¬ p^m ∣ 60) :
    ‖(2:PadicAlgCl p)‖^l * (((p:ℝ)⁻¹)^m)^q < ‖(i.factorial:PadicAlgCl p)‖ := by
  rw [← pow_mul]
  have hm : 0 < m := by
    by_contra! h
    exact hd (by simp [show m = 0 by omega])
  by_cases h2 : p = 2
  · subst p
    have hm' : 3 ≤ m := by
      by_contra! h
      interval_cases m <;> exact hd (by decide)
    have hu : ‖(2:PadicAlgCl 2)‖ = ((2:ℕ):ℝ)⁻¹ := by simpa using primeNorm (p:=2)
    rw [hu, ← pow_add]
    apply factorialLower (by omega)
    have := Nat.mul_le_mul_right q hm'
    omega
  have hu : ‖(2:PadicAlgCl p)‖ = 1 := by
    have hn : ¬p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
    simpa using natUnit hn
  rw [hu, one_pow,one_mul]
  by_cases h3 : p = 3
  · subst p
    have hm' : 2 ≤ m := by
      by_contra! h
      exact hd (by rw [show m=1 by omega]; decide)
    by_cases hq1 : q = 1
    · apply normLess
      intro hd'
      have hh : 3^2 ∣ Nat.factorial 5 :=
        (pow_dvd_pow 3 (show 2 ≤ m*q by rwa [hq1,mul_one])).trans
          (hd'.trans (Nat.factorial_dvd_factorial (by omega)))
      exact (by decide : ¬3^2 ∣ Nat.factorial 5) hh
    · apply factorialLower (by omega)
      have := Nat.mul_le_mul_right q hm'
      omega
  have h5 := hp.out.five_le_of_ne_two_of_ne_three h2 h3
  apply factorialLower (by omega)
  have h6 : 6 ≤ (p-1)*m := by
    by_cases h5' : p = 5
    · have hm' : 2 ≤ m := by
        by_contra! h
        exact hd (by rw [h5',show m=1 by omega]; decide)
      rw [h5']; omega
    · have hp' := hp.out.eq_two_or_odd
      have := Nat.mul_le_mul_left (p-1) hm
      omega
  rw [← mul_assoc]
  have := Nat.mul_le_mul_right q h6
  omega

private lemma termBound (hl : l = 1 ∨ l = 2) (hq : 0 < q)
    (hi : i = l+3*q) (hk : k = j+2*q) (hd : ¬ p^m ∣ 60)
    (hK : ‖(K:PadicAlgCl p)‖ ≤ ((p:ℝ)⁻¹)^m) :
    ‖(coef i j:PadicAlgCl p)‖ * ‖(K:PadicAlgCl p)‖^q < ‖(coef l k:PadicAlgCl p)‖ := by
  have hdiv := normDvd (p:=p) (leading_dvd hl hq hi hk)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,norm_mul,norm_mul,norm_pow] at hdiv
  have hz : 0 < ‖(coef l k:PadicAlgCl p)‖ := by
    exact norm_pos_iff.mpr (by exact_mod_cast (coef_pos l k).ne')
  have hf : 0 < ‖(i.factorial:PadicAlgCl p)‖ := by
    exact norm_pos_iff.mpr (by exact_mod_cast Nat.factorial_ne_zero i)
  have hh := factorialBound hl hq hi hd
  have hh' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hK q)
    (pow_nonneg (norm_nonneg (2:PadicAlgCl p)) l)).trans_lt hh
  apply lt_of_mul_lt_mul_right _ hf.le
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_lt ?_
  rw [mul_right_comm, mul_comm _ ‖(coef l k:PadicAlgCl p)‖]
  exact mul_lt_mul_of_pos_left hh' hz


private lemma sumStrict {ι : Type*} {f : ι → PadicAlgCl p} {r : ℝ} {s : Finset ι}
    (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact addLt (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A nonconstant coefficient must attain the norm of the leading coefficient. -/
lemma lowerTerm (p : ℕ) [Fact p.Prime] (hl : l ≤ 2) (he : 2*l+3*k=n) (h : Relation n K) :
    ∃ i j q : ℕ, 0 < q ∧ i = l+3*q ∧ k = j+2*q ∧
      ‖(coef l k:PadicAlgCl p)‖ ≤ ‖(coef i j:PadicAlgCl p)‖ * ‖(K:PadicAlgCl p)‖^q := by
  by_contra! hn
  let f (r : ℕ × ℕ) := (coef r.1 r.2:PadicAlgCl p) * (-(K:PadicAlgCl p))^(r.1/3)
  have hh : (∑ r ∈ indices n, f r) = 0 := by
    have hc := congrArg (fun x : ℚ => (x:PadicAlgCl p)) h
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_zero] using hc
  have hmem := inIndices.mpr he
  rw [← Finset.sum_erase_add _ f hmem] at hh
  have hf : f (l,k) = (coef l k:PadicAlgCl p) := by
    simp [f,show l/3=0 by omega]
  have hz : 0 < ‖(coef l k:PadicAlgCl p)‖ :=
    norm_pos_iff.mpr (by exact_mod_cast (coef_pos l k).ne')
  have hu : ‖∑ r ∈ (indices n).erase (l,k), f r‖ < ‖(coef l k:PadicAlgCl p)‖ := by
    apply sumStrict hz
    rintro ⟨i,j⟩ hmem'
    obtain ⟨hne,hh'⟩ := Finset.mem_erase.mp hmem'
    obtain ⟨hi,hk⟩ := exponents hl he hh'
    have hq : 0 < i/3 := by
      by_contra! h
      exact hne (Prod.ext (by change i=l; omega) (by change j=k; omega))
    simp only [f, norm_mul, norm_pow, norm_neg]
    exact hn i j (i/3) hq hi hk
  rw [eq_neg_of_add_eq_zero_left hh, hf, norm_neg] at hu
  exact lt_irrefl _ hu

lemma unitsBound (hl : l = 1 ∨ l = 2) (he : 2*l+3*k=n) (h : Relation n K)
    {z : ℕ} (hz : K = z) : z ∣ 60 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p m hp hd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,j,q,hq,hi,hk,hu⟩ := lowerTerm p (by omega : l ≤ 2) he h
  by_contra hh
  have hK : ‖(K:PadicAlgCl p)‖ ≤ ((p:ℝ)⁻¹)^m := by
    rw [hz,Rat.cast_natCast]
    exact normPow hd
  exact (termBound hl hq hi hk hh hK).not_ge hu

lemma thirdsBound (he : 2*0+3*k=n) (h : Relation n K)
    {z : ℕ} (hz : 3*K = z) : z ∣ 9 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p m hp hd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,j,q,hq,_,_,hu⟩ := lowerTerm p (by decide : 0 ≤ 2) he h
  rw [coef, Nat.cast_ofNat] at hu
  have h3 : ‖(3:PadicAlgCl p)‖ ≤ 1 := by
    simpa using norm_natCast_le_one (PadicAlgCl p) 3
  have hK : ‖(3:PadicAlgCl p)‖ ≤ ‖(K:PadicAlgCl p)‖ := by
    by_contra! hlt
    have hh := pow_le_pow_of_le_one (norm_nonneg _) (hlt.trans_le h3).le (show 1 ≤ q by omega)
    rw [pow_one] at hh
    exact (hu.trans ((mul_le_of_le_one_left (by positivity)
      (norm_natCast_le_one _ _)).trans hh)).not_gt hlt
  have h9 : ‖((9:ℕ):PadicAlgCl p)‖ ≤ ‖(z:PadicAlgCl p)‖ := by
    rw [show (9:ℕ)=3*3 by decide,Nat.cast_mul,Nat.cast_ofNat,norm_mul,← Rat.cast_natCast,
      ← hz,Rat.cast_mul,Rat.cast_ofNat,norm_mul]
    exact mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  by_contra hnd
  exact (normLess hnd).not_ge (h9.trans (normPow hd))

end MSW.Trace
