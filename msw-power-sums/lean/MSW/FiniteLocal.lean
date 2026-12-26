module

public import MSW.Invariants

@[expose] public section

noncomputable section
namespace MSW.Finite
open CKW IsUltrametricDist

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F] {x y : F}

lemma addLeft (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

lemma addRight (h : ‖x‖ < ‖y‖) : ‖x + y‖ = ‖y‖ := by
  rw [add_comm, addLeft h]

lemma addLe {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le hx hy)

lemma addLt {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (norm_add_le_max _ _).trans_lt (max_lt hx hy)

lemma subLe {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact addLe hx (by rwa [norm_neg])

omit [IsUltrametricDist F] in
lemma powerLe (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

lemma powerDiff (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖x^n - y^n‖ ≤ ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = x*(x^n-y^n)+y^n*(x-y) by ring]
    apply addLe
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans ih
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (powerLe hy n)

lemma powerStep (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖(1+x)^n-1‖ ≤ ‖x‖ := by
  simpa using powerDiff (addLe norm_one.le hx) norm_one.le n

lemma powerError (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖(1+x)^n - 1 - (n:F)*x‖ ≤ ‖x‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (1+x)^(n+1)-1-((n+1:ℕ):F)*x =
      ((1+x)^n-1-(n:F)*x)+((1+x)^n-1)*x by push_cast; ring]
    apply addLe ih
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_right (powerStep hx n) (norm_nonneg _)

lemma powerUnit (hx : ‖x‖ < 1) {n : ℕ} (hn : ‖(n:F)‖ = 1) :
    ‖(1+x)^n - 1‖ = ‖x‖ := by
  by_cases hz : x = 0
  · simp [hz]
  have lt : ‖(1+x)^n-1-(n:F)*x‖ < ‖(n:F)*x‖ := by
    rw [norm_mul, hn, one_mul]
    exact (powerError hx.le _).trans_lt (by
      rw [sq]; exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) hx)
  simpa [hn, norm_mul] using addRight lt

end

variable {p : ℕ} [hp : Fact p.Prime]

lemma natNorm (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  simpa using PadicAlgCl.norm_extends p (n : ℚ_[p])

lemma ratNorm (q : ℚ) : ‖(q : PadicAlgCl p)‖ = ‖(q : ℚ_[p])‖ := by
  simpa using PadicAlgCl.norm_extends p (q : ℚ_[p])

lemma primeNorm : ‖(p : PadicAlgCl p)‖ = (p:ℝ)⁻¹ := by
  rw [natNorm, Padic.norm_p]

lemma natUnit {n : ℕ} (hn : ¬p ∣ n) : ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [natNorm, Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]
  exact hn

lemma gap {q : ℚ} (hq : ‖(q : PadicAlgCl p)‖ < 1) :
    ‖(q : PadicAlgCl p)‖ ≤ (p:ℝ)⁻¹ := by
  rw [ratNorm] at *
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (q : ℚ_[p]) 0).mp (by simpa only [zpow_zero] using hq)

lemma intDvd {n : ℤ} {k : ℕ} (h : ‖(n : PadicAlgCl p)‖ ≤ ((p:ℝ)⁻¹)^k) :
    (p : ℤ)^k ∣ n := by
  apply (Padic.norm_int_le_pow_iff_dvd n k).mp
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← PadicAlgCl.norm_extends p, map_intCast]
  exact h

lemma integral {q : ℚ} (h : ∀ (p : ℕ) [Fact p.Prime], ‖(q : PadicAlgCl p)‖ ≤ 1) :
    ∃ m : ℤ, q = m := by
  refine ⟨q.num, ((Rat.den_eq_one_iff q).mp ?_).symm⟩
  by_contra! hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  have hq := h p
  rw [ratNorm, Rat.cast_def, norm_div, div_le_one (norm_pos_iff.mpr (by exact_mod_cast q.den_ne_zero))] at hq
  have hnum := Padic.norm_intCast_lt_one_iff.mp
    (hq.trans_lt (Padic.norm_natCast_lt_one_iff.mpr hd))
  have hh := Nat.dvd_gcd (Int.natCast_dvd.mp hnum) hd
  rw [q.reduced.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

private lemma primeChoose {k : ℕ} (hk : k + 1 < p) : p ∣ p.choose (k+1) := by
  have he := Nat.add_one_mul_choose_eq (p-1) k
  rw [Nat.sub_add_cancel hp.out.pos] at he
  have hd : p ∣ p.choose (k+1) * (k+1) := he ▸ dvd_mul_right _ _
  exact (hp.out.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt (by omega) hk)

private lemma binomialTail {F : Type*} [Field F] (t : F) {m : ℕ} (hm : 2 ≤ m) :
    (1+t)^m - 1 - (m:F)*t =
      (∑ k ∈ Finset.range (m-2), t^(k+2) * (m.choose (k+2) : F)) + t^m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  conv_lhs => rw [add_comm (1:F), add_pow, Finset.sum_range_succ,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.zero_add, pow_one, Nat.choose_one_right, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, Nat.add_sub_cancel]
  ring

variable {t : PadicAlgCl p}

/-- In the strict range the linear term dominates, including at the prime itself. -/
lemma powerPrime (ht : ‖t‖ < 1) (hr : ‖t‖^(p-1) < (p:ℝ)⁻¹) :
    ‖(1+t)^p-1‖ = ‖(p : PadicAlgCl p)‖ * ‖t‖ := by
  by_cases hz : t = 0
  · simp [hz]
  have ht0 := norm_pos_iff.mpr hz
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have lt : ‖(1+t)^p - 1 - (p:PadicAlgCl p)*t‖ < ‖(p:PadicAlgCl p)*t‖ := by
    rw [binomialTail t hp.out.two_le, norm_mul, primeNorm]
    apply addLt
    · refine lt_of_le_of_lt (b := ‖t‖^2 * (p:ℝ)⁻¹) ?_ ?_
      · apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
        intro i hi
        have hi' := Finset.mem_range.mp hi
        obtain ⟨u, hu⟩ := primeChoose (p := p) (k := i+1) (by omega)
        rw [hu, Nat.cast_mul, norm_mul, norm_pow, norm_mul, primeNorm]
        exact mul_le_mul (pow_le_pow_of_le_one ht0.le ht.le (by omega))
          (mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _ _))
          (by positivity) (by positivity)
      · rw [mul_comm, sq]
        exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left ht0 ht) (by positivity)
    · rw [norm_pow, show ‖t‖^p = ‖t‖^(p-1)*‖t‖ by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]]
      exact mul_lt_mul_of_pos_right hr ht0
  simpa only [sub_add_cancel, norm_mul] using addRight lt

lemma powerExact {n : ℕ} (hn : 0 < n) (ht : ‖t‖ < 1) (hr : ‖t‖^(p-1) < (p:ℝ)⁻¹) :
    ‖(1+t)^n-1‖ = ‖(n : PadicAlgCl p)‖ * ‖t‖ := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨m, rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hlt := lt_mul_of_one_lt_left hm hp.out.one_lt
      have hle := powerStep ht.le p
      have hh := ih m hlt hm (hle.trans_lt ht)
        ((pow_le_pow_left₀ (norm_nonneg _) hle (p-1)).trans_lt hr)
      rw [show 1 + ((1+t)^p - 1) = (1+t)^p by ring, ← pow_mul, powerPrime ht hr] at hh
      rw [hh, Nat.cast_mul, norm_mul]
      ring
    · rw [powerUnit ht (natUnit h), natUnit h, one_mul]

end MSW.Finite
