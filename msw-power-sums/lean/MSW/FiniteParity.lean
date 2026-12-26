module

public import MSW.FiniteLocal

@[expose] public section

noncomputable section
namespace MSW.Finite
open CKW IsUltrametricDist

variable {p : ℕ} [hp : Fact p.Prime] {x y : PadicAlgCl p} {a b c m n : ℕ}

lemma oddPower (ha : S x y a = 0) (ho : Odd a) : 1 + x^a = (-y)^a := by
  rw [ho.neg_pow]
  exact eq_neg_of_add_eq_zero_left ha

lemma oddPair (hx : x ≠ 0) (hs : ‖x‖ < 1) (ha : 0 < a) (hab : a < b)
    (hao : Odd a) (hbo : Odd b) (sa : S x y a = 0) (sb : S x y b = 0) :
    p ∣ b ∧ ((‖x^a‖^(p-1) < (p:ℝ)⁻¹) →
      ‖(b : PadicAlgCl p)‖ * ‖x‖^a ≤ ‖x‖^b) := by
  have h₁ : ‖x^a‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs ha.ne'
  have h₂ : ‖x^b‖ < ‖x^a‖ := by
    rw [norm_pow, norm_pow]
    exact pow_right_strictAnti₀ (norm_pos_iff.mpr hx) hs hab
  have hh : ‖(1+x^a)^b-1‖ ≤ ‖x^b‖ := by
    rw [oddPower sa hao, ← pow_mul, Nat.mul_comm, pow_mul, ← oddPower sb hbo]
    exact powerStep (h₂.trans h₁).le _
  constructor
  · by_contra hn
    rw [powerUnit h₁ (natUnit hn)] at hh
    exact h₂.not_ge hh
  · intro hr
    rw [powerExact (ha.trans hab) h₁ hr, norm_pow, norm_pow] at hh
    exact hh

lemma evenIdentity (hm : Odd m) (hn : Even n) (sm : S x y m = 0) (sn : S x y n = 0) :
    (1+x^m)^n = -(1+x^n)^m := by
  rw [oddPower sm hm, ← pow_mul, Nat.mul_comm, pow_mul, hn.neg_pow,
    show 1+x^n = -(y^n) from eq_neg_of_add_eq_zero_left sn, hm.neg_pow, neg_neg]

lemma mixedPrime (hs : ‖x‖ < 1) (hm : Odd m) (hn : Even n) (np : 0 < n)
    (sm : S x y m = 0) (sn : S x y n = 0) : p = 2 := by
  have H (r s : ℕ) (hr : 0 < r) : ‖(1+x^r)^s-1‖ < 1 := by
    have hu : ‖x^r‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs hr.ne'
    exact (powerStep hu.le _).trans_lt hu
  have hh := addLt (H m n hm.pos) (H n m np)
  rw [evenIdentity hm hn sm sn, show -(1+x^n)^m-1+((1+x^n)^m-1) = -2 by ring, norm_neg] at hh
  have hh' : ‖((2:ℕ) : PadicAlgCl p)‖ < 1 := by simpa using hh
  rw [natNorm, Padic.norm_natCast_lt_one_iff] at hh'
  exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hh'

lemma evenNorm {x y : PadicAlgCl 2} (hs : ‖x‖ < 1) (hm : Odd m)
    (hn : Even n) (np : 0 < n) (sm : S x y m = 0) (sn : S x y n = 0) :
    ‖(1+x^m)^n+1‖ = ‖x‖^n := by
  have hu : ‖x^n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs np.ne'
  have h' : ¬2 ∣ m := by rw [Nat.odd_iff] at hm; omega
  rw [evenIdentity hm hn sm sn, show -(1+x^n)^m+1 = -((1+x^n)^m-1) by ring, norm_neg,
    powerUnit hu (natUnit h'), norm_pow]

private lemma twoNorm : ‖(2 : PadicAlgCl 2)‖ = (2:ℝ)⁻¹ := by
  simpa using primeNorm (p:=2)

private lemma evenLarge {x y : PadicAlgCl 2} (hx : x ≠ 0) (hs : ‖x‖ < 1)
    (hsq : ‖x‖^2 ≤ (2:ℝ)⁻¹) (hm : Odd m) (hn : Even n) (np : 2 < n)
    (sm : S x y m = 0) (sn : S x y n = 0) :
    m = 1 ∧ Odd (n/2) := by
  have h₀ := norm_pos_iff.mpr hx
  have he := Nat.even_iff.mp hn
  have hu : ‖x^m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ h₀.le hs hm.pos.ne'
  have hhalf : (1+x^m)^n = ((1+x^m)^2)^(n/2) := by
    rw [← pow_mul, show 2 * (n/2) = n by omega]
  have hh : ‖((1+x^m)^2)^(n/2)-1‖ = (2:ℝ)⁻¹ := by
    rw [← hhalf, show (1+x^m)^n-1 = (1+x^m)^n+1+(-2) by ring,
      addRight (by rw [evenNorm hs hm hn (by omega) sm sn, norm_neg, twoNorm]
                   exact (pow_right_strictAnti₀ h₀ hs np).trans_le hsq), norm_neg, twoNorm]
  let t := (1+x^m)^2-1
  have ht : ‖t‖ = ‖x^m‖^2 := by
    have hpow : ‖t‖ ≤ 1 := subLe (powerLe (addLe norm_one.le hu.le) _) norm_one.le
    have hle := powerStep hpow (n/2)
    rw [show 1+t = (1+x^m)^2 by unfold t; ring, hh] at hle
    have ht' : ‖(2 : PadicAlgCl 2)*x^m‖ < ‖t‖ := by
      rw [norm_mul, twoNorm]
      exact (mul_lt_of_lt_one_right (by norm_num) hu).trans_le hle
    have hv := addLeft (x:=t) (y:=-(2*x^m)) (by rwa [norm_neg])
    rw [show t + -(2*x^m) = (x^m)^2 by unfold t; ring, norm_pow] at hv
    exact hv.symm
  have ht1 : ‖t‖ ≤ (2:ℝ)⁻¹ := by
    rw [ht, norm_pow, ← pow_mul]
    have hm' := hm.pos
    exact (pow_le_pow_of_le_one h₀.le hs.le (by omega)).trans hsq
  have ht2 : ‖t‖ = (2:ℝ)⁻¹ := by
    have hle := powerStep (ht1.trans (by norm_num)) (n/2)
    rw [show 1+t = (1+x^m)^2 by unfold t; ring, hh] at hle
    exact le_antisymm ht1 hle
  constructor
  · by_contra h
    rw [ht, norm_pow, ← pow_mul] at ht2
    have hm' := hm.pos
    exact ((pow_right_strictAnti₀ h₀ hs (show 2 < m*2 by omega)).trans_le hsq).ne ht2
  · rw [Nat.odd_iff]
    by_contra h
    have hd : 2 ∣ n/2 := by omega
    have hsmall : ‖((n/2 : ℕ) : PadicAlgCl 2)‖ < 1 := by
      rw [natNorm, Padic.norm_natCast_lt_one_iff]; exact hd
    have hu' : ‖t‖ < 1 := ht2.trans_lt (by norm_num)
    have hlt := addLt ((powerError hu'.le (n/2)).trans_lt
      (show ‖t‖^2 < (2:ℝ)⁻¹ by rw [ht2]; norm_num))
      (show ‖((n/2:ℕ):PadicAlgCl 2)*t‖ < (2:ℝ)⁻¹ by
        rw [norm_mul, ht2]; exact mul_lt_of_lt_one_left (by norm_num) hsmall)
    rw [sub_add_cancel, show 1+t = (1+x^m)^2 by unfold t; ring, hh] at hlt
    exact lt_irrefl _ hlt


private lemma evenPairTwo {x y : PadicAlgCl 2} (hx : x ≠ 0) (hs : ‖x‖ < 1)
    (hsq : ‖x‖^2 ≤ (2:ℝ)⁻¹) (hm : Odd m) (hb : Even b) (hc : Even c)
    (bp : 0 < b) (bc : b < c) (sm : S x y m = 0) (sb : S x y b = 0) (sc : S x y c = 0) :
    False := by
  have eb := Nat.even_iff.mp hb
  have ec := Nat.even_iff.mp hc
  obtain ⟨rfl,hco⟩ := evenLarge hx hs hsq hm hc (by omega) sm sc
  have bgt : 2 < b := by
    by_contra h
    have h2 : b = 2 := by omega
    subst b
    have hi := evenIdentity hm hb sm sb
    simp only [pow_one] at hi
    have hz : 1+x+x^2 = 0 := by linear_combination hi/2
    have hh := addLeft (x := 1+x) (y := x^2)
      (by rw [addLeft (by simpa using hs), norm_one, norm_pow]; exact pow_lt_one₀
            (norm_nonneg _) hs (by decide))
    rw [hz, norm_zero, addLeft (by simpa using hs), norm_one] at hh
    exact zero_ne_one hh
  have hbo := (evenLarge hx hs hsq hm hb bgt sm sb).2
  let u := -((1+x^1)^2)-1
  have hu : ‖u‖ < 1 := by
    have hh := addLt (show ‖(1+x^1)^2-1‖ < 1 by
      rw [pow_one]; exact (powerStep hs.le _).trans_lt hs)
      (show ‖(2:PadicAlgCl 2)‖ < 1 by rw [twoNorm]; norm_num)
    rwa [show u = -((1+x^1)^2-1+2) by unfold u; ring, norm_neg]
  have H (n : ℕ) (hn : Even n) (hn' : Odd (n/2)) (np : 0 < n) (sn : S x y n = 0) :
      ‖x‖^n = ‖u‖ := by
    have hdiv : ¬ 2 ∣ n/2 := by rw [Nat.odd_iff] at hn'; omega
    have he := Nat.even_iff.mp hn
    rw [← evenNorm hs hm hn np sm sn, ← powerUnit hu (natUnit hdiv),
      show 1+u = -((1+x^1)^2) by unfold u; ring, hn'.neg_pow, ← pow_mul,
      show 2 * (n/2) = n by omega, show -(1+x^1)^n-1 = -((1+x^1)^n+1) by ring, norm_neg]
  exact (pow_right_strictAnti₀ (norm_pos_iff.mpr hx) hs bc).ne
    ((H c hc hco (by omega) sc).trans (H b hb hbo bp sb).symm)

lemma evenPair (hx : x ≠ 0) (hs : ‖x‖ < 1)
    (hsq : ‖x‖^2 ≤ (p:ℝ)⁻¹) (hm : Odd m) (hb : Even b) (hc : Even c)
    (bp : 0 < b) (bc : b < c) (sm : S x y m = 0) (sb : S x y b = 0) (sc : S x y c = 0) :
    False := by
  have h2 := mixedPrime hs hm hb bp sm sb
  subst p
  exact evenPairTwo hx hs (by simpa using hsq) hm hb hc bp bc sm sb sc

lemma mixedOdd (hx : x ≠ 0) (hs : ‖x‖ < 1)
    (hm : Even m) (hb : Odd b) (hc : Odd c) (mp : 0 < m) (bc : b < c)
    (sm : S x y m = 0) (sb : S x y b = 0) (sc : S x y c = 0) : False := by
  have h2 := mixedPrime hs hb hm mp sb sm
  have hd := (oddPair hx hs hb.pos bc hb hc sb sc).1
  rw [Nat.odd_iff] at hc
  rw [h2] at hd
  omega

/-- No mixed-parity solution can have a nonunit ratio at a finite place. -/
lemma badOdd (hx : x ≠ 0) (hs : ‖x‖ < 1) (hsq : ‖x‖^2 ≤ (p:ℝ)⁻¹)
    (deg : Degrees a b c) (sa : S x y a = 0) (sb : S x y b = 0) (sc : S x y c = 0) :
    Odd a ∧ Odd b ∧ Odd c := by
  obtain ⟨ap,ab,bc,g⟩ := deg
  rcases Nat.even_or_odd a with ha|ha <;> rcases Nat.even_or_odd b with hb|hb <;>
    rcases Nat.even_or_odd c with hc|hc
  · have h := Nat.dvd_gcd (Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb))
      (even_iff_two_dvd.mp hc)
    omega
  · exact (evenPair hx hs hsq hc ha hb ap ab sc sa sb).elim
  · exact (evenPair hx hs hsq hb ha hc ap (ab.trans bc) sb sa sc).elim
  · exact (mixedOdd hx hs ha hb hc ap bc sa sb sc).elim
  · exact (evenPair hx hs hsq ha hb hc (ap.trans ab) bc sa sb sc).elim
  · exact (mixedOdd hx hs hb ha hc (ap.trans ab) (ab.trans bc) sb sa sc).elim
  · exact (mixedOdd hx hs hc ha hb (ap.trans (ab.trans bc)) ab sc sa sb).elim
  · exact ⟨ha,hb,hc⟩

end MSW.Finite
