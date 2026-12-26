module

public import MSW.FiniteParity

@[expose] public section

noncomputable section
namespace MSW.Finite
open CKW

variable {a b c : ℕ} {I J K D : ℚ}

/-- The two vanishing equations convert the normalized discriminant to a product.
In particular, if 2a ≥ b it is integral at every finite place. -/
lemma discrim {F : Type*} [Field F] [CharZero F] {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (ab : a < b) (h : b ≤ 2*a)
    (sa : S x y a = 0) (sb : S x y b = 0) (iv : Invariants (b-a) I J K D x y) :
    (D:F) = (x^(b-a)-y^(b-a))^6 * ((x*y)^2)^(2*a-b) := by
  let d := b-a
  have he : b = a + d := by unfold d; omega
  unfold S at sa sb
  rw [he, pow_add, pow_add] at sb
  have hy' : y^d-1 = x^a * (x^d-y^d) := by linear_combination y^d * sa - sb
  have hx' : 1-x^d = y^a * (x^d-y^d) := by linear_combination sb - x^d * sa
  rw [iv.diff, div_eq_iff (pow_ne_zero _ (mul_ne_zero hx hy)), hy', hx', pow_mul, mul_assoc ((x^(b-a)-y^(b-a))^6),
    ← pow_add, show 2*a-b+(b-a) = a by omega, ← pow_mul, Nat.mul_comm 2, pow_mul,
    mul_pow x y]
  change (x^a*(x^d-y^d)*(y^a*(x^d-y^d))*(x^d-y^d))^2 =
    (x^d-y^d)^6 * (x^a*y^a)^2
  ring

lemma discrimInt (h : Realizations a b c I J K D) (ab : a < b) (hb : b ≤ 2*a) :
    ∃ z : ℤ, D = z ∧ z.natAbs ≤ 64 := by
  have hd : ∃ z : ℤ, D = z := by
    apply integral
    intro p _
    obtain ⟨x,y,hx,hy,h1,h2,sa,sb,_,iv⟩ := h.finite p
    rw [discrim hx hy ab hb sa sb iv, norm_mul]
    have hxy : ‖x*y‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (powerLe (subLe (powerLe h1 _) (powerLe h2 _)) _)).trans (powerLe (powerLe hxy _) _)
  obtain ⟨z,hz⟩ := hd
  refine ⟨z,hz,?_⟩
  obtain ⟨x,y,hx,hy,h1,h2,sa,sb,iv⟩ := h.arch
  have ht : ‖x^(b-a)-y^(b-a)‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    linarith [powerLe h1 (b-a), powerLe h2 (b-a)]
  have hd' : ‖(D:ℂ)‖ ≤ 64 := by
    rw [discrim hx hy ab hb sa sb iv, norm_mul, norm_pow]
    have hxy : ‖x*y‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
    refine (mul_le_of_le_one_right (by positivity) (powerLe (powerLe hxy _) _)).trans ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) ht _).trans (by norm_num)
  rw [hz, Rat.cast_intCast, Complex.norm_intCast] at hd'
  have h' : |z| ≤ (64 : ℤ) := by exact_mod_cast hd'
  have hz1 := abs_le.mp h'
  omega

variable {p : ℕ} [hp : Fact p.Prime] {x y : PadicAlgCl p}

lemma discrimBound (h : Realizations a b c I J K D)
    (ab : a < b) (hx : x ≠ 0) (hy : y ≠ 0) (hs : ‖x‖ < 1) (hy' : ‖y‖ = 1)
    (hsq : ‖x‖^2 ≤ (p:ℝ)⁻¹) (p3 : 3 ≤ p) (sa : S x y a = 0) (sb : S x y b = 0)
    (iv : Invariants (b-a) I J K D x y) : 2*a < b+4 := by
  by_contra! hn
  obtain ⟨z,hz,hz'⟩ := discrimInt h ab (by omega)
  have he := discrim hx hy ab (by omega) sa sb iv
  have hu : ‖x^(b-a)-y^(b-a)‖ = 1 := by
    rw [sub_eq_add_neg, addRight (by
      rw [norm_pow, norm_neg, norm_pow, hy', one_pow]
      exact pow_lt_one₀ (norm_nonneg _) hs (by omega)), norm_neg, norm_pow, hy', one_pow]
  have hnorm : ‖(z:PadicAlgCl p)‖ = (‖x‖^2)^(2*a-b) := by
    rw [← Rat.cast_intCast, ← hz, he, norm_mul, norm_pow, hu, one_pow, one_mul, norm_pow,
      norm_pow, norm_mul, hy', mul_one]
  have hnz : z ≠ 0 := by
    have hz0 := norm_pos_iff.mpr hx
    have hpos : 0 < ‖(z:PadicAlgCl p)‖ := hnorm.symm ▸ (by positivity)
    exact fun heq => (norm_pos_iff.mp hpos) (by rw [heq, Int.cast_zero])
  have hd : (p:ℤ)^4 ∣ z := by
    apply intDvd
    rw [hnorm]
    exact (pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hs.le)
      (show 4 ≤ 2*a-b by omega)).trans (pow_le_pow_left₀ (sq_nonneg _) hsq _)
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hd'
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hd'
  have h3 := Nat.pow_le_pow_left p3 4
  omega

private lemma exponential {m : ℕ} (hm : 4 ≤ m) : 4*m + 6 ≤ 3^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

omit hp in
private lemma oddGap (ab : a < b) (bc : b < c) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (p3 : 3 ≤ p) (pb : p ∣ b) (pc : p ∣ c) : 4 ≤ (c-a)/2 := by
  have op : ¬ 2 ∣ p := fun h => (show ¬ 2 ∣ b by rw [Nat.odd_iff] at hb; omega)
    (h.trans pb)
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr op
  rw [Nat.odd_iff] at ha hb hc
  have hd := cop.mul_dvd_of_dvd_of_dvd (show 2 ∣ c-b by omega) (Nat.dvd_sub pc pb)
  have := Nat.le_of_dvd (show 0 < c-b by omega) hd
  omega

/-- Away from the critical slope the binomial estimate forces an exponentially large
degree, incompatible with the archimedean bound on the discriminant. -/
lemma critical (h : Realizations a b c I J K D) (deg : Degrees a b c)
    (hx : x ≠ 0) (hy : y ≠ 0) (hs : ‖x‖ < 1) (hy' : ‖y‖ = 1)
    (hsq : ‖x‖^2 ≤ (p:ℝ)⁻¹) (sa : S x y a = 0) (sb : S x y b = 0)
    (sc : S x y c = 0) (iv : Invariants (b-a) I J K D x y) :
    p = 3 ∧ a = 1 ∧ 3 ∣ b ∧ 3 ∣ c ∧ ‖x‖^2 = (p:ℝ)⁻¹ := by
  obtain ⟨ha,hb,hc⟩ := badOdd hx hs hsq deg sa sb sc
  obtain ⟨ap, ab, bc, _⟩ := deg
  have pb := (oddPair hx hs ap ab ha hb sa sb).1
  obtain ⟨pc,hpow⟩ := oddPair hx hs ap (ab.trans bc) ha hc sa sc
  have p3 : 3 ≤ p := by
    have pp := hp.out.two_le
    rw [Nat.odd_iff] at hb
    by_contra! hlt
    rw [show p = 2 by omega] at pb
    omega
  have gap4 := oddGap ab bc ha hb hc p3 pb pc
  have hx0 := norm_pos_iff.mpr hx
  have hge : (p:ℝ)⁻¹ ≤ ‖x^a‖^(p-1) := by
    by_contra! hlt
    let m := (c-a)/2
    have hbound := discrimBound h ab hx hy hs hy' hsq p3 sa sb iv
    have hle : ‖(c : PadicAlgCl p)‖ ≤ ((p:ℝ)⁻¹)^m := by
      apply le_of_mul_le_mul_right _ (pow_pos hx0 a)
      refine (hpow hlt).trans ?_
      have hm : 2*m+a ≤ c := by unfold m; omega
      exact (pow_le_pow_of_le_one hx0.le hs.le hm).trans (by
        rw [pow_add, pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hsq _) (by positivity))
    have hd := intDvd (n := c) (p := p) (k := m) (by simpa using hle)
    have hd' : p^m ∣ c := by exact_mod_cast hd
    have hc' := Nat.le_of_dvd (show 0 < c by omega) hd'
    have hh : 4*m + 6 ≤ c := (exponential gap4).trans ((Nat.pow_le_pow_left p3 _).trans hc')
    unfold m at hh
    omega
  rw [norm_pow, ← pow_mul] at hge
  have hle := (pow_right_strictAnti₀ hx0 hs).le_iff_ge.mp (hsq.trans hge)
  have he : a * (p-1) ≤ 2 := hle
  have hpa : 3 = p ∧ 1 = a := by
    have := Nat.mul_le_mul_left a (show 2 ≤ p-1 by omega)
    have := Nat.mul_le_mul_right (p-1) ap
    omega
  refine ⟨hpa.1.symm,hpa.2.symm,hpa.1.symm ▸ pb,hpa.1.symm ▸ pc,hsq.antisymm ?_⟩
  rwa [show a * (p-1) = 2 by rw [← hpa.1, ← hpa.2]] at hge

end MSW.Finite
