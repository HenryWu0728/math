module

public import MSW.FiniteDiff

@[expose] public section

noncomputable section
namespace MSW

open CKW

variable {a b c : ℕ} {I J K D : ℚ}

lemma Invariants.swap {F : Type*} [Field F] [CharZero F] {x y : F} {d : ℕ}
    (h : Invariants d I J K D x y) : Invariants d I J K D y x := by
  constructor
  · rw [h.first]; ring
  · rw [h.joint]; ring
  · rw [h.second]; ring
  · rw [h.diff]; ring

namespace Finite
variable {p : ℕ} [hp : Fact p.Prime] {x y : PadicAlgCl p}

private def Conditions (p : ℕ) [Fact p.Prime] (a b c : ℕ) (I J K : ℚ) : Prop :=
  ‖(I : PadicAlgCl p)‖ ≤ 1 ∧ ‖((J-1:ℚ) : PadicAlgCl p)‖ = 1 ∧
  ‖((3*K:ℚ) : PadicAlgCl p)‖ ≤ 1 ∧
  (‖(K : PadicAlgCl p)‖ ≤ 1 ∨ (a = 1 ∧ 3 ∣ b ∧ 3 ∣ c))

/-- A small coordinate gives the reciprocal of the second invariant a known norm.
Rationality of that invariant provides the half-integral slope bound. -/
lemma reciprocalNorm (hs : ‖x‖ < 1) (hy : ‖y‖ = 1)
    (iv : Invariants (b-a) I J K D x y) :
    ‖((K⁻¹:ℚ) : PadicAlgCl p)‖ = ‖x‖^2 := by
  have ht : ‖x*y+x+y‖ = 1 := by
    rw [addRight (by rw [hy]; exact addLt (by rwa [norm_mul, hy, mul_one]) hs), hy]
  rw [Rat.cast_inv, iv.second, inv_div, norm_div, norm_pow, norm_mul, hy, mul_one,
    norm_pow, ht, one_pow, div_one]

private lemma bad (h : Realizations a b c I J K D) (deg : Degrees a b c)
    (hx : x ≠ 0) (hy : y ≠ 0) (hs : ‖x‖ < 1) (hy' : ‖y‖ = 1)
    (sa : S x y a = 0) (sb : S x y b = 0) (sc : S x y c = 0)
    (iv : Invariants (b-a) I J K D x y) : Conditions p a b c I J K := by
  have hh := reciprocalNorm hs hy' iv
  have hsq : ‖x‖^2 ≤ (p:ℝ)⁻¹ := by
    rw [← hh]
    exact gap (hh.trans_lt (pow_lt_one₀ (norm_nonneg _) hs (by decide)))
  obtain ⟨rfl,ha,hb,hc,hx2⟩ := critical h deg hx hy hs hy' hsq sa sb sc iv
  have hz : x+y+1 = 0 := by
    simp only [S,ha,pow_one] at sa
    linear_combination sa
  unfold Conditions
  refine ⟨?_,?_,?_,Or.inr ⟨ha,hb,hc⟩⟩
  · simp [iv.first,hz]
  · simp [iv.joint,hz]
  · rw [Rat.cast_mul, Rat.cast_ofNat, norm_mul]
    have h3 : ‖(3:PadicAlgCl 3)‖ = ‖(K:PadicAlgCl 3)‖⁻¹ := by
      rw [Rat.cast_inv, norm_inv] at hh
      rw [hh, hx2]
      simpa using primeNorm (p := 3)
    rw [h3]
    exact inv_mul_le_one

private lemma unitSum {m : ℕ} (ho : Odd m)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖x^m+y^m‖ = 1) : ‖x+y‖ = 1 := by
  refine le_antisymm (addLe hx.le hy.le) ?_
  have h := powerDiff hx.le (show ‖-y‖ ≤ 1 by rw [norm_neg, hy]) m
  rwa [ho.neg_pow, sub_neg_eq_add, sub_neg_eq_add, hz] at h

private lemma good {m : ℕ} (ho : Odd m) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (sm : S x y m = 0) (iv : Invariants (b-a) I J K D x y) : Conditions p a b c I J K := by
  have hxy : ‖x*y‖ = 1 := by rw [norm_mul, hx, hy, one_mul]
  have h1 := addLe (addLe hx.le hy.le) (norm_one (α := PadicAlgCl p)).le
  have h2 := addLe (addLe hxy.le hx.le) hy.le
  have hK : ‖(K:PadicAlgCl p)‖ ≤ 1 := by
    rw [iv.second, norm_div, norm_pow (x*y), hxy, one_pow, div_one]
    exact powerLe h2 _
  unfold Conditions
  refine ⟨?_,?_,?_,Or.inl hK⟩
  · rw [iv.first, norm_div, hxy, div_one]
    exact powerLe h1 _
  · unfold S at sm
    have hxy' := unitSum ho hx hy (by
      rw [show x^m+y^m = -1 by linear_combination sm, norm_neg, norm_one])
    have hx' := unitSum ho hx (norm_one (α := PadicAlgCl p)) (by
      rw [one_pow, show x^m+1 = -y^m by linear_combination sm, norm_neg, norm_pow, hy, one_pow])
    have hy' := unitSum ho hy (norm_one (α := PadicAlgCl p)) (by
      rw [one_pow, show y^m+1 = -x^m by linear_combination sm, norm_neg, norm_pow, hx, one_pow])
    have hne := norm_ne_zero_iff.mp (hxy.trans_ne one_ne_zero)
    rw [Rat.cast_sub, Rat.cast_one, iv.joint, div_sub_one hne,
      show (x+y+1)*(x*y+x+y)-x*y = (x+y)*(x+1)*(y+1) by ring, norm_div, norm_mul,
      norm_mul, hx', hy', hxy', hxy]
    norm_num
  · rw [Rat.cast_mul, Rat.cast_ofNat, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 3)).trans hK

private lemma existsOdd (deg : Degrees a b c) (sa : S x y a = 0)
    (sb : S x y b = 0) (sc : S x y c = 0) : ∃ m, Odd m ∧ S x y m = 0 := by
  rcases Nat.even_or_odd a with ha|ha
  · rcases Nat.even_or_odd b with hb|hb
    · rcases Nat.even_or_odd c with hc|hc
      · have h := Nat.dvd_gcd (Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb))
          (even_iff_two_dvd.mp hc)
        rw [deg.gcd] at h
        omega
      · exact ⟨c,hc,sc⟩
    · exact ⟨b,hb,sb⟩
  · exact ⟨a,ha,sa⟩

private lemma atPrime (h : Realizations a b c I J K D) (deg : Degrees a b c) :
    Conditions p a b c I J K := by
  obtain ⟨x,y,hx,hy,h1,h2,sa,sb,sc,iv⟩ := h.finite p
  rcases h1.eq_or_lt with he|he <;> rcases h2.eq_or_lt with hf|hf
  · obtain ⟨m,ho,sm⟩ := existsOdd deg sa sb sc
    exact good ho he hf sm iv
  · have sw (m : ℕ) (hm : S x y m = 0) : S y x m = 0 := by
      simpa only [S,add_right_comm] using hm
    exact bad h deg hy hx hf he (sw _ sa) (sw _ sb) (sw _ sc) iv.swap
  · exact bad h deg hx hy he hf sa sb sc iv
  · have hsmall : ‖x^a+y^a‖ < 1 := by
      apply addLt <;> rw [norm_pow]
      · exact pow_lt_one₀ (norm_nonneg _) he deg.ap.ne'
      · exact pow_lt_one₀ (norm_nonneg _) hf deg.ap.ne'
    unfold S at sa
    rw [show x^a+y^a = -1 by linear_combination sa, norm_neg, norm_one] at hsmall
    exact (lt_irrefl _ hsmall).elim

lemma rationalUnit {q : ℚ} (h : ∀ p : ℕ, ∀ [Fact p.Prime], ‖(q:PadicAlgCl p)‖ = 1) :
    q = 1 ∨ q = -1 := by
  obtain ⟨m,hm⟩ := integral (q:=q) (fun p _ => (h p).le)
  obtain ⟨n,hn⟩ := integral (q:=q⁻¹) (fun p _ => by rw [Rat.cast_inv, norm_inv, h p, inv_one])
  have hq : q ≠ 0 := by
    intro h0
    have h2 := h 2
    rw [h0, Rat.cast_zero, norm_zero] at h2
    exact zero_ne_one h2
  have hi : IsUnit m := by
    refine isUnit_iff_exists_inv.mpr ⟨n,?_⟩
    have hh := mul_inv_cancel₀ hq
    rw [hn,hm] at hh
    exact_mod_cast hh
  rw [hm]
  rcases Int.isUnit_iff.mp hi with h' | h' <;> simp [h']

end Finite

/-- The finite-place restrictions on the rational unordered triple.
The only possible denominator of K is 3 and occurs only in the first-degree case. -/
theorem Realizations.integral (h : Realizations a b c I J K D) (deg : Degrees a b c) :
    IntegralInvariants a b c I J K := by
  have H := fun (p : ℕ) [Fact p.Prime] => Finite.atPrime (p:=p) h deg
  constructor
  · exact Finite.integral (fun p _ => (H p).1)
  · rcases Finite.rationalUnit (q:=J-1) (fun p _ => (H p).2.1) with h'|h'
    · right; linarith
    · left; linarith
  · exact Finite.integral (fun p _ => (H p).2.2.1)
  · by_cases hh : a = 1 ∧ 3 ∣ b ∧ 3 ∣ c
    · exact Or.inr hh
    · exact Or.inl (Finite.integral (fun p _ => (H p).2.2.2.resolve_right hh))

end MSW
