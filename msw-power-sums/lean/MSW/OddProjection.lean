module

public import MSW.OddField

@[expose] public section

/-!
Compare the values at n and 3n with the intersection of the two
linear equations. The combination F(3n) - 3F(n) removes the linear
part of each cube modulo 32, so no power series or inverses are needed.
-/
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R]

private theorem cube_shift {d u r f : R}
    (e : d*u=r+f) (hu : (2:R) ∣ u-1) (hf : (8:R) ∣ f) :
    ∃ t, d^3*u^3-3*d^2*f = r^3+32*t := by
  obtain ⟨z,hz⟩ := hu
  obtain ⟨v,rfl⟩ := hf
  rw [show r = d*u-8*v by linear_combination -e, show u = 1+2*z by linear_combination hz]
  refine ⟨3*d^2*v*(z+z^2)-6*d*(1+2*z)*v^2+16*v^3,?_⟩
  ring

theorem cube_projection {A B U V f g J : R}
    (e : 1+A*U+B*V = 0) (h : f=1+A^2*U+B^2*V) (k : g=1+A^2*U^3+B^2*V^3)
    (hu : (2:R) ∣ U-1) (hv : (2:R) ∣ V-1)
    (hf : ∃ (s : ℤ) (t : R), f=8*s*J+32*t)
    (hg : ∃ (s : ℤ) (t : R), g=8*s*J+32*t) :
    ∃ (s : ℤ) (t : R), (A-B)*(A-1)*(B-1)*((A+B-1)^2-4*A*B) =
      8*s*(A*B*(A-B)^3*J)+32*t := by
  obtain ⟨s,t,ef⟩ := hf
  obtain ⟨m,n,eg⟩ := hg
  have h8 : (8:R) ∣ f := ⟨s*J+4*t,by linear_combination ef⟩
  obtain ⟨v,a⟩ := cube_shift (d:=A*(A-B)) (r:=B-1) (by linear_combination -B*e-h) hu h8
  obtain ⟨w,b⟩ := cube_shift (d:=B*(A-B)) (r:=1-A) (by linear_combination A*e+h) hv (dvd_neg.mpr h8)
  refine ⟨m-3*s,A*B*(A-B)^3*(n-3*t)-(B*v+A*w),?_⟩
  push_cast
  linear_combination A*B*(A-B)^3*(eg-k-3*ef) - B*a - A*b

variable [IsDomain R] [Field k] (D : Place R k) [CharP k 2]

private theorem parity_projection [CharZero R] {N J : R} (hn : D.rd N ≠ 0) (hj : D.rd J ≠ 0)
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

theorem discriminant {p q : k} (pq : p+q=1) :
    ∃ t, (D.lf p + D.lf q - 1)^2 - 4*D.lf p*D.lf q = 16*t ∧
      D.rd t ^ 4 = (1+p*q)*(p*q)^2 := by
  obtain ⟨a,b,rfl,rfl,ab⟩ := odd_roots pq
  obtain ⟨c,e,f⟩ := D.odd_carry ab
  refine ⟨c*(1-c)*(c-D.lf b)*(c-D.lf a),?_,?_⟩
  · rw [map_pow,map_pow]
    have w : 1+D.lf a+D.lf b=2*c := e
    rw [show D.lf b = 2*c-1-D.lf a by linear_combination w]
    ring
  simp only [map_mul,map_sub,map_one,rd_lf,mul_pow]
  have h : D.rd c ^ 4 = 1+a^2*b^2 := by grind
  have i : (1-D.rd c)^4 = a^2*b^2 := by grind
  have j : (D.rd c-b)^4 = a^2 := by grind
  have l : (D.rd c-a)^4 = b^2 := by grind
  rw [h,i,j,l]
  ring

theorem odd_obstruction [CharZero R] {p q : k}
    (pq : p+q=1) (pn : p ≠ 0) (qn : q ≠ 0) (nc : 1+p*q ≠ 0)
    {L M : R} {n : ℕ} (hn : Odd n)
    (z : 1+D.lf p*(1+2*L)^n+D.lf q*(1+2*M)^n = 0)
    (j : D.rd (oddJ (D.lf p) (D.lf q) L M) = 1+p*q)
    (g : ∀ i : ℕ, Odd i → ∃ (s : ℤ) (v : R),
      oddF (D.lf p) (D.lf q) L M i = 8*s*oddJ (D.lf p) (D.lf q) L M + 32*v) :
    p^7 = 1 ∧ q^7 = 1 := by
  have hu (A : R) : (2:R) ∣ (1+2*A)^n-1 := by
    obtain ⟨t,e⟩ := odd_principal_pow hn A
    exact ⟨A+2*t,by linear_combination e⟩
  have h := cube_projection z rfl
    (show oddF (D.lf p) (D.lf q) L M (n*3) = _ by unfold oddF; rw [pow_mul,pow_mul])
    (hu L) (hu M) (g n hn) (g (n*3) (hn.mul (by decide)))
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
    apply D.parity_projection (by rw [i]; exact mul_ne_zero pnq tn) (by rw [l]; exact mul_ne_zero pnq nc)
    rw [show 16*(N*t)=N*(16*t) by ring]
    exact h
  rw [i,l] at a
  rw [mul_left_cancel₀ pnq a] at b
  apply odd_seven pq
  apply mul_left_cancel₀ nc
  rw [←b]
  ring

end MSW.Place
