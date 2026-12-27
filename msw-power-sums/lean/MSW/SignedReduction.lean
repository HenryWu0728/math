module

public import MSW.Global
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Reduction to triples of primitive indices

A zero at the middle index excludes index zero. Inverting all three
coordinates if necessary leaves two positive indices. Their common
divisor with the remaining index is absorbed into the coordinates.
-/

noncomputable section
namespace MSW

private theorem encard_bound {s : Set ℤ}
    (h : ∀ i j k, i ∈ s → j ∈ s → k ∈ s → i < j → j < k → False) : s.encard ≤ 2 := by
  rcases le_or_gt s.encard 1 with u|u
  · exact u.trans (by norm_num)
  obtain ⟨i,hi,j,hj,ij⟩ := (Set.one_lt_encard_iff_nontrivial.mp u).exists_lt
  have sub : s ⊆ {i,j} := by
    intro k hk
    rcases lt_trichotomy k i with ki|rfl|ik
    · exact (h k i j hk hi hj ki ij).elim
    · exact Or.inl rfl
    rcases lt_trichotomy k j with kj|rfl|jk
    · exact (h i k j hi hk hj ik kj).elim
    · exact Or.inr rfl
    · exact (h i j k hi hj hk ij jk).elim
  exact (Set.encard_mono sub).trans_eq (Set.encard_pair ij.ne)

variable (pos : ∀ {a b c : ℕ}, CKW.Degrees a b c → NoExceptions a b c)
    (neg : ∀ {a b c : ℕ}, 0<a → 0<b → b<c → (a.gcd b).gcd c=1 →
      ∀ {x y : ℂ}, x≠0 → y≠0 → ¬ Torsion x y →
      S x⁻¹ y⁻¹ a = 0 → S x y b = 0 → S x y c = 0 → False)
include pos neg

private theorem primitive_reduction {x y : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (nt : ¬ Torsion x y) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (bc : b < c)
    (za : (a < b ∧ S x y a = 0) ∨ S x⁻¹ y⁻¹ a = 0)
    (zb : S x y b = 0) (zc : S x y c = 0) : False := by
  let g := (a.gcd b).gcd c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have gab : g ∣ a.gcd b := Nat.gcd_dvd_left _ _
  have ga := gab.trans (Nat.gcd_dvd_left _ _)
  have gb := gab.trans (Nat.gcd_dvd_right _ _)
  have gc : g ∣ c := Nat.gcd_dvd_right _ _
  have cop : ((a/g).gcd (b/g)).gcd (c/g) = 1 := by
    rw [Nat.gcd_div ga gb, Nat.gcd_div gab gc]
    exact Nat.div_self hg
  have ha' := Nat.div_pos (Nat.le_of_dvd ha ga) hg
  have hb' := Nat.div_pos (Nat.le_of_dvd hb gb) hg
  have bc' : b/g < c/g := Nat.lt_of_mul_lt_mul_left (a:=g) (by
    rw [Nat.mul_div_cancel' gb, Nat.mul_div_cancel' gc]
    exact bc)
  have hx' := pow_ne_zero g hx
  have hy' := pow_ne_zero g hy
  have nt' : ¬ Torsion (x^g) (y^g) := by
    rintro ⟨k,hk,ex,ey⟩
    exact nt ⟨g*k,Nat.mul_pos hg hk,by rw [pow_mul,ex],by rw [pow_mul,ey]⟩
  have reduce {u v : ℂ} {m : ℕ} (dv : g ∣ m) (e : S u v m = 0) :
      S (u^g) (v^g) (m/g) = 0 := by
    rw [S, ← pow_mul, ← pow_mul, Nat.mul_div_cancel' dv]
    exact e
  rcases za with ⟨ab,za⟩|za
  · have ab' : a/g < b/g := Nat.lt_of_mul_lt_mul_left (a:=g) (by
      rw [Nat.mul_div_cancel' ga, Nat.mul_div_cancel' gb]
      exact ab)
    have d : CKW.Degrees (a/g) (b/g) (c/g) := ⟨ha',ab',bc',cop⟩
    have p : Point (a/g) (b/g) (c/g) (x^g) (y^g) :=
      ⟨hx',hy',reduce ga za,reduce gb zb,reduce gc zc⟩
    have q : Point (a/g) (b/g) (c/g) (y^g) (x^g) := ⟨hy',hx',
      by simpa only [S,add_right_comm] using p.za,
      by simpa only [S,add_right_comm] using p.zb,
      by simpa only [S,add_right_comm] using p.zc⟩
    exact nt' ⟨3,by decide,cube_of_zero d (pos d) p,cube_of_zero d (pos d) q⟩
  · have e := reduce ga za
    rw [inv_pow,inv_pow] at e
    exact neg ha' hb' bc' cop hx' hy' nt' e (reduce gb zb) (reduce gc zc)

private theorem middle_positive {x y : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (nt : ¬ Torsion x y) {i j k : ℤ}
    (ij : i < j) (jk : j < k) (hj : 0 < j)
    (zi : 1+x^i+y^i=0) (zj : 1+x^j+y^j=0) (zk : 1+x^k+y^k=0) : False := by
  lift j to ℕ using hj.le
  lift k to ℕ using (hj.trans jk).le
  rw [zpow_natCast,zpow_natCast] at zj zk
  rcases lt_trichotomy i 0 with hn|rfl|hp
  · have he : i = -(((-i).toNat : ℕ) : ℤ) := by omega
    rw [he,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,← inv_pow,← inv_pow] at zi
    exact primitive_reduction pos neg hx hy nt (a:=(-i).toNat) (b:=j) (c:=k)
      (by omega) (by omega) (by omega) (.inr zi) zj zk
  · norm_num at zi
  · lift i to ℕ using hp.le
    rw [zpow_natCast,zpow_natCast] at zi
    exact primitive_reduction pos neg hx hy nt (a:=i) (b:=j) (c:=k)
      (by omega) (by omega) (by omega) (.inl ⟨by omega,zi⟩) zj zk

/-- No three distinct signed zero indices for a triple with a nontorsion ratio. -/
theorem signed_bound {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (nt : (¬ ∃ n : ℕ, 0<n ∧ (x/y)^n=1) ∨
      (¬ ∃ n : ℕ, 0<n ∧ (y/z)^n=1) ∨ (¬ ∃ n : ℕ, 0<n ∧ (x/z)^n=1)) :
    {n : ℤ | x^n + y^n + z^n = 0}.encard ≤ 2 := by
  have h : ¬ Torsion (x/z) (y/z) := by
    rintro ⟨n,hn,e,f⟩
    rcases nt with u|u|u
    · exact u ⟨n,hn,by rw [← div_div_div_cancel_right₀ hz x y,div_pow,e,f,div_one]⟩
    · exact u ⟨n,hn,f⟩
    · exact u ⟨n,hn,e⟩
  have normalize (n : ℤ) (e : x^n+y^n+z^n=0) : 1+(x/z)^n+(y/z)^n=0 := by
    have zn := zpow_ne_zero n hz
    rw [div_zpow,div_zpow]
    field_simp
    linear_combination e
  apply encard_bound
  intro i j k zi zj zk ij jk
  have e := normalize i zi
  have f := normalize j zj
  have g := normalize k zk
  rcases lt_trichotomy j 0 with hn|rfl|hp
  · have hi : ¬ Torsion (x/z)⁻¹ (y/z)⁻¹ := by
      rintro ⟨n,hN,a,b⟩
      rw [inv_pow,inv_eq_one] at a b
      exact h ⟨n,hN,a,b⟩
    apply middle_positive pos neg (inv_ne_zero (div_ne_zero hx hz))
      (inv_ne_zero (div_ne_zero hy hz)) hi (neg_lt_neg jk) (neg_lt_neg ij) (neg_pos.mpr hn)
    · simpa only [inv_zpow,zpow_neg,inv_inv] using g
    · simpa only [inv_zpow,zpow_neg,inv_inv] using f
    · simpa only [inv_zpow,zpow_neg,inv_inv] using e
  · norm_num at f
  · exact middle_positive pos neg (div_ne_zero hx hz) (div_ne_zero hy hz) h ij jk hp e f g

end MSW
