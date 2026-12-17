module

public import CKW.Cube

@[expose] public section

/-! Replace fractional exponents by integer exponents to a controlled precision. -/
namespace CKW

theorem pickExponent {m j : ℕ} (hm : ¬ 3 ∣ m) (hj : ¬ 3 ∣ j) (ne : j ≠ m) (e : ℕ) :
    ∃ s b : ℕ, ¬ 3 ∣ b ∧ ¬ 3 ∣ (1+3^s*b) ∧
      j ≡ m*(1+3^s*b) [MOD 3^((s+1)*e+1)] := by
  let a := m+j+1
  let L := (a+1)*e+1
  let q := 3^(L+a)
  have hq : 1 < q := one_lt_pow₀ (by decide) (by unfold L; omega)
  have cp := (Nat.prime_three.coprime_iff_not_dvd.mpr hm).symm.pow_right (L+a)
  obtain ⟨i,_,hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime cp hq
  have hi' : 1 ≡ m*i [MOD q] := by
    unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hq]; exact hi.symm
  let n := i*j+q
  have hn : j ≡ m*n [MOD q] := by
    have h1 : i*j ≡ i*j+q [MOD q] := by simp [Nat.ModEq]
    have h2 := hi'.mul_right j
    rw [one_mul,mul_assoc] at h2
    exact h2.trans (h1.mul_left m)
  have np : 1 < n := by unfold n; omega
  obtain ⟨s,b,hb,hs⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=n-1) (by omega) 3 (by decide)
  have eq : n = 1+3^s*b := by omega
  have sn : s < a := by
    by_contra! h
    have hn' : 1 ≡ n [MOD 3^a] := (Nat.modEq_iff_dvd' (by omega)).mpr
      (hs.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ h) b)
    have he := (hn.of_dvd (pow_dvd_pow 3 (show a ≤ L+a by omega))).trans
      (hn'.symm.mul_left m)
    rw [mul_one] at he
    have ha : a < 3^a := Nat.lt_pow_self (by decide)
    exact ne (he.eq_of_lt_of_lt (by unfold a at *; omega) (by unfold a at *; omega))
  have hp : ¬ 3 ∣ n := by
    intro h
    exact hj ((hn.dvd_iff (dvd_pow_self _ (show L+a ≠ 0 by unfold L; omega))).mpr
      (dvd_mul_of_dvd_right h m))
  refine ⟨s,b,hb,eq ▸ hp,?_⟩
  rw [← eq]
  exact hn.of_dvd (pow_dvd_pow 3 (by
    have := Nat.mul_le_mul_right e (show s+1 ≤ a+1 by omega)
    unfold L; omega))

namespace Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] (D : Place R k)
variable {x y : R} {m j : ℕ}

lemma lf_cancel {a : k} (h : a ≠ 0) : D.lf a * D.lf a⁻¹ = 1 := by
  rw [← map_mul,mul_inv_cancel₀ h,map_one]

lemma principal {z : R} (hz : D.rd z ≠ 0) : D.Lo (z*D.lf (D.rd z)⁻¹ - 1) 1 := by
  apply D.small
  simp [mul_inv_cancel₀ hz]

lemma index_eq {r a b : ℕ} (h : a ≡ b [MOD 3^r]) (z : R) (hz : D.Lo (z-1) 1) :
    D.tr (r+1) (z^a) = D.tr (r+1) (z^b) := by
  have hp : D.tr (r+1) z ^ (3^r) = 1 := by
    simpa only [map_pow,one_pow,map_one] using (hz.grow r).eq
  rw [map_pow,map_pow]
  have H (c : ℕ) : D.tr (r+1) z ^ c = D.tr (r+1) z ^ (c % (3^r)) := by
    calc
      _ = D.tr (r+1) z ^ (c % 3^r + 3^r*(c/3^r)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hp,one_pow,mul_one]
  rw [H a,H b,show a % 3^r = b % 3^r from h]

def diff (z : R) (m : ℕ) : R := z^m - D.lf (D.rd z ^ m)

lemma split_power (hx : D.rd x ≠ 0) (m : ℕ) :
    (x*D.lf (D.rd x)⁻¹)^m = 1 + D.diff x m * D.lf (D.rd x ^ m)⁻¹ := by
  have h := D.lf_cancel (pow_ne_zero m hx)
  rw [mul_pow,← map_pow,inv_pow, diff,sub_mul,h]; ring

lemma approx {r n : ℕ} (hx : D.rd x ≠ 0) (h : j ≡ m*n [MOD 3^r]) :
    D.Lo (x^j - D.lf (D.rd x ^ j) *
      (1+D.diff x m * D.lf (D.rd x ^ m)⁻¹)^n) (r+1) := by
  have H := D.index_eq h _ (D.principal hx)
  rw [pow_mul, D.split_power hx m] at H
  have eq : D.lf (D.rd x ^ j) * (x*D.lf (D.rd x)⁻¹)^j = x^j := by
    rw [mul_pow,← map_pow D.lf, inv_pow,mul_left_comm,D.lf_cancel (pow_ne_zero _ hx),mul_one]
  apply D.same.mp
  rw [map_mul,← H,← map_mul,eq]

lemma diff_small (x : R) (m : ℕ) : D.Lo (D.diff x m) 1 := by
  apply D.small; simp [diff]

lemma split_exact (x : R) (m : ℕ) :
    x^m = D.lf (D.rd x ^ m) + D.diff x m := by unfold diff; ring
end Place
end CKW
