module
public import CKW.Profile

@[expose] public section
noncomputable section
namespace CKW.Profile

variable {m j s u t v : ℕ}
private theorem Digit.le (hm : ¬3∣m) (h : Digit m j s u) (g : Digit m j t v) :
    t ≤ s := by
  by_contra! e
  have hg := g.2.of_dvd (pow_dvd_pow 3 (show s+1 ≤ t+1 by omega))
  have hc := Nat.ModEq.cancel_left_of_coprime
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hm).pow_left (s+1))
    (h.2.symm.trans hg)
  have hd := Nat.ModEq.add_left_cancel' 1 hc
  have hv : 3^(s+1) ∣ 3^t*v := dvd_mul_of_dvd_left (pow_dvd_pow 3 e) _
  have h' := (hd.dvd_iff (dvd_refl _)).mpr hv
  rw [pow_succ] at h'
  exact h.1 (Nat.dvd_of_mul_dvd_mul_left (by positivity) h')

theorem Digit.unique (K : Type*) [Field K] [CharP K 3] (hm : ¬3∣m)
    (h : Digit m j s u) (g : Digit m j t v) : s=t ∧ (u:K)=(v:K) := by
  have he := Nat.le_antisymm (g.le hm h) (h.le hm g)
  subst t
  have hc := Nat.ModEq.cancel_left_of_coprime
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hm).pow_left (s+1))
    (h.2.symm.trans g.2)
  have hd := Nat.ModEq.add_left_cancel' 1 hc
  rw [pow_succ] at hd
  exact ⟨rfl,CharP.natCast_eq_natCast' K 3
    (Nat.ModEq.mul_left_cancel' (by positivity) hd)⟩


/-- The congruence in the test computes precisely ν₃(|j-m|).
The formula covers either ordering of the two prime-to-three parts. -/
theorem Digit.index (hm : ¬3∣m) (hne : j ≠ m) (h : Digit m j s u) :
    s = vIndex ((j-m)+(m-j)) := by
  have spec (n : ℕ) : j ≡ m [MOD 3^n] ↔ n ≤ vIndex ((j-m)+(m-j)) := by
    rw [vIndex,← multiplicity_dvd_iff_le (show j-m+(m-j) ≠ 0 by omega)]
    rcases le_total j m with hj|hj
    · rw [Nat.modEq_iff_dvd' hj,Nat.sub_eq_zero_of_le hj,zero_add]
    · rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' hj,Nat.sub_eq_zero_of_le hj,add_zero]
  have rel (n : ℕ) (hn : n ≤ s+1) :
      n ≤ vIndex ((j-m)+(m-j)) ↔ 3^n ∣ 3^s*u := by
    rw [← spec]
    have hj := h.2.of_dvd (pow_dvd_pow 3 hn)
    have cp := (Nat.prime_three.coprime_iff_not_dvd.mpr hm).pow_left n
    constructor
    · intro e
      have ha : 1+3^s*u ≡ 1+0 [MOD 3^n] := Nat.ModEq.cancel_left_of_coprime cp
        ((hj.symm.trans e).trans (by rw [add_zero,mul_one]))
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 ha)
    · intro e
      have ha := ((Nat.modEq_zero_iff_dvd.mpr e).add_left 1).mul_left m
      exact hj.trans (by simpa only [add_zero,mul_one] using ha)
  refine Nat.le_antisymm ((rel s (by omega)).mpr (dvd_mul_right _ _)) ?_
  by_contra! hs
  have hu := (rel (s+1) le_rfl).mp hs
  rw [pow_succ] at hu
  exact h.1 (Nat.dvd_of_mul_dvd_mul_left (by positivity) hu)

/-- Only the two nonzero ternary digits have to be tried. -/
theorem digit_exists (hm : ¬3∣m) (hj : ¬3∣j) (hne : j ≠ m) :
    ∃ u : ℕ, (u = 1 ∨ u = 2) ∧ Digit m j (vIndex ((j-m)+(m-j))) u := by
  obtain ⟨s,b,hb,_,he⟩ := pickExponent hm hj hne 1
  have d : Digit m j s b :=
    ⟨hb,he.of_dvd (pow_dvd_pow 3 (by omega))⟩
  rw [← d.index hm hne]
  refine ⟨b%3,by omega,by omega,d.2.trans ?_⟩
  rw [pow_succ]
  exact ((((Nat.mod_modEq b 3).symm).mul_left' (3^s)).add_left 1).mul_left m

end CKW.Profile
