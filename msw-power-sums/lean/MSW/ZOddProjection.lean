module

public import MSW.ZOddBase

@[expose] public section

/-! # A discriminant obstruction from an odd index of either sign -/
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] (D : Place R k) [CharP k 2]

private theorem zparity_projection [CharZero R] {N J : R} (hn : D.rd N ≠ 0) (hj : D.rd J ≠ 0)
    (h : ∃ (s : ℤ) (t : R), 16*N=8*s*J+32*t) : D.rd N = D.rd J := by
  obtain ⟨s,t,e⟩ := h
  have a : 2*N=s*J+4*t := by
    apply mul_left_cancel₀ (show (8:R) ≠ 0 by norm_num)
    linear_combination e
  rcases Int.even_or_odd s with ⟨r,rfl⟩ | ⟨r,rfl⟩
  · push_cast at a
    have b : N=r*J+2*t := by
      apply mul_left_cancel₀ D.at_two.ne
      linear_combination a
    have c := congrArg D.rd b
    simp only [map_add,map_mul,map_intCast,map_ofNat,CharTwo.two_eq_zero,zero_mul,add_zero] at c
    rcases Int.even_or_odd r with ⟨d,rfl⟩ | ⟨d,rfl⟩
    · simp [CharTwo.add_self_eq_zero] at c
      exact (hn c).elim
    · simpa [CharTwo.two_eq_zero] using c
  · have b := congrArg D.rd a
    have h4 : (4:k) = 0 := by grind
    simp [map_ofNat,h4,CharTwo.two_eq_zero] at b
    exact (hj b.symm).elim

variable [PerfectRing k 2]

theorem zodd_obstruction [CharZero R] {p q : k}
    (pq : p+q=1) (pn : p ≠ 0) (qn : q ≠ 0) (nc : 1+p*q ≠ 0)
    {L M : R} {n : ℤ} (hn : Odd n)
    (z : 1+D.lf p*(1+2*L)^n+D.lf q*(1+2*M)^n = 0)
    (j : D.rd (oddJ (D.lf p) (D.lf q) L M) = 1+p*q)
    (g : ∀ i : ℤ, Odd i → ∃ (s : ℤ) (v : R),
      zoddF (D.lf p) (D.lf q) L M i = 8*s*oddJ (D.lf p) (D.lf q) L M + 32*v) :
    p^7 = 1 ∧ q^7 = 1 := by
  have hu (A : R) : (2:R) ∣ (1+2*A)^n-1 := by
    obtain ⟨t,e⟩ := D.zodd_principal_pow hn A
    exact ⟨A+2*t,by linear_combination e⟩
  have h := cube_projection z rfl
    (show zoddF (D.lf p) (D.lf q) L M (n*3) = _ by unfold zoddF; rw [show (3:ℤ) = ↑(3:ℕ) by rfl,zp_mul_nat,zp_mul_nat])
    (hu L) (hu M) (g n hn) (g (n*3) (hn.mul (show Odd (3:ℤ) by decide)))
  obtain ⟨t,e,b⟩ := D.discriminant pq
  rw [e] at h
  let N := (D.lf p - D.lf q)*(D.lf p - 1)*(D.lf q - 1)
  let J := D.lf p * D.lf q * (D.lf p - D.lf q)^3 * oddJ (D.lf p) (D.lf q) L M
  have i : D.rd (N*t) = p*q*D.rd t := by
    unfold N
    simp only [map_mul,map_sub,map_one,rd_lf]
    grind
  have l : D.rd J = p*q*(1+p*q) := by
    unfold J
    simp only [map_mul,map_sub,map_pow,rd_lf,j]
    grind
  have pnq := mul_ne_zero pn qn
  have tn : D.rd t ≠ 0 := by
    intro te
    rw [te,zero_pow (by decide)] at b
    exact mul_ne_zero nc (pow_ne_zero _ pnq) b.symm
  have a : D.rd (N*t) = D.rd J := by
    apply D.zparity_projection (by rw [i]; exact mul_ne_zero pnq tn) (by rw [l]; exact mul_ne_zero pnq nc)
    rw [show 16*(N*t)=N*(16*t) by ring]
    exact h
  rw [i,l] at a
  rw [mul_left_cancel₀ pnq a] at b
  apply odd_seven pq
  apply mul_left_cancel₀ nc
  rw [←b]
  ring

end MSW.Place
