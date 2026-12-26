module

public import MSW.Residue

@[expose] public section

/-!
First binary digits of a zero with odd indices. The first carry gives a
quadratic equation in the residue of each power. Distinct roots also give
uniqueness of the lift by a two-by-two determinant.
-/
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]

theorem odd_cast_one {j : ℕ} (hj : Odd j) : (j:k) = 1 := by
  obtain ⟨t, rfl⟩ := hj
  simp [CharTwo.two_eq_zero]

theorem odd_sum {x y : R} {j : ℕ} (h : S x y j = 0) :
    D.rd x ^ j + D.rd y ^ j = 1 := by
  have e := congrArg D.rd h
  simp only [S, map_add, map_one, map_pow, map_zero] at e
  grind

omit [CharP k 2] in
theorem odd_secant {x X : R} (h : D.rd x = D.rd X) (j : ℕ) :
    ∃ u, x^j-X^j = (x-X)*u ∧ D.rd x * D.rd u = (j:k)*D.rd x^j := by
  induction j with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨u,e,t⟩ := ih
    refine ⟨x^j + X*u, ?_, ?_⟩
    · rw [pow_succ, pow_succ]
      linear_combination X*e
    · rw [map_add, map_pow, map_mul, ←h, Nat.cast_succ, pow_succ]
      linear_combination D.rd x*t

theorem odd_solve {m n : ℕ} (hm : Odd m) (hn : Odd n) {x y X Y : R}
    (rx : D.rd x = D.rd X) (ry : D.rd y = D.rd Y)
    (zm : S x y m = 0) (zn : S x y n = 0)
    (ne : D.rd x ^ m ≠ D.rd x ^ n) :
    ∃ u v r s, x-X = u*S X Y m + v*S X Y n ∧ y-Y = r*S X Y m + s*S X Y n := by
  obtain ⟨a,ea,ra⟩ := D.odd_secant rx m
  obtain ⟨b,eb,rb⟩ := D.odd_secant ry m
  obtain ⟨c,ec,rc⟩ := D.odd_secant rx n
  obtain ⟨d,ed,rd⟩ := D.odd_secant ry n
  rw [odd_cast_one hm,one_mul] at ra rb
  rw [odd_cast_one hn,one_mul] at rc rd
  have det : D.rd (a*d-b*c) ≠ 0 := by
    intro h'
    rw [map_sub,map_mul,map_mul] at h'
    apply ne
    have t : D.rd x ^ m * D.rd y ^ n - D.rd y ^ m * D.rd x ^ n = 0 := by
      rw [←ra,←rb,←rc,←rd]
      linear_combination D.rd x * D.rd y * h'
    linear_combination t + D.rd x ^ n * D.odd_sum zm - D.rd x ^ m * D.odd_sum zn
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp ((D.un _).mp det)
  refine ⟨-d*z,b*z,c*z,-a*z,?_,?_⟩
  · unfold S at *
    linear_combination d*z*(zm-ea-eb) - b*z*(zn-ec-ed) + (x-X)*hz
  · unfold S at *
    linear_combination a*z*(zn-ec-ed) - c*z*(zm-ea-eb) + (y-Y)*hz

/-- Uniqueness at a transverse residue point for two odd indices. -/
theorem odd_unique {m n : ℕ} (hm : Odd m) (hn : Odd n) {x y X Y : R}
    (rx : D.rd x = D.rd X) (ry : D.rd y = D.rd Y)
    (zm : S x y m = 0) (zn : S x y n = 0)
    (wm : S X Y m = 0) (wn : S X Y n = 0)
    (ne : D.rd x ^ m ≠ D.rd x ^ n) : x = X ∧ y = Y := by
  obtain ⟨u,v,r,s,h,g⟩ := D.odd_solve hm hn rx ry zm zn ne
  simp only [wm,wn,mul_zero,add_zero,sub_eq_zero] at h g
  exact ⟨h,g⟩

variable [PerfectRing k 2]

private theorem two_lift {p q : k} (h : p+q=1) : (2:R) ∣ 1+D.lf p+D.lf q := by
  apply D.at_two.dvd
  apply D.vanish.mp
  rw [map_add, map_add, map_one, add_assoc, ←D.lift_add, h, map_one, map_one]
  exact CharTwo.add_self_eq_zero _

theorem odd_roots {p q : k} (h : p+q=1) :
    ∃ a b : k, p=a^2 ∧ q=b^2 ∧ a+b=1 := by
  obtain ⟨a,rfl⟩ := (frobeniusEquiv k 2).surjective p
  obtain ⟨b,rfl⟩ := (frobeniusEquiv k 2).surjective q
  refine ⟨a,b,rfl,rfl,(frobeniusEquiv k 2).injective ?_⟩
  rw [map_add, h, map_one]

/-- First carry for a sum of Teichmüller representatives. -/
theorem odd_carry {p q : k} (h : p+q=1) :
    ∃ c : R, 1+D.lf p+D.lf q=2*c ∧ D.rd c ^ 2 = 1+p*q := by
  obtain ⟨a,b,rfl,rfl,ab⟩ := odd_roots h
  obtain ⟨v,e⟩ := D.two_lift ab
  refine ⟨1 + 2*(v^2-v) - D.lf a*D.lf b, ?_, ?_⟩
  · rw [map_pow, map_pow]
    linear_combination (D.lf a + D.lf b - 1 + 2*v)*e
  · simp only [map_sub,map_add,map_one,map_mul,map_ofNat,rd_lf,CharTwo.two_eq_zero]
    grind

omit [CharP k 2] [PerfectRing k 2] in
theorem odd_principal {x : R} (hx : D.rd x ≠ 0) (h : (2:R) ∣ x - D.lf (D.rd x)) :
    ∃ L, x = D.lf (D.rd x) * (1+2*L) := by
  obtain ⟨v,e⟩ := h
  obtain ⟨L,rfl⟩ := (show D.lf (D.rd x) ∣ v from ((D.un _).mp (by simpa)).dvd)
  exact ⟨L,by linear_combination e⟩

def H (L : R) := L + L^2

omit [IsDomain R] in
theorem odd_principal_pow {j : ℕ} (hj : Odd j) (L : R) :
    ∃ t, (1+2*L)^j = 1+2*L+4*t := by
  obtain ⟨r,rfl⟩ := hj
  induction r with
  | zero => exact ⟨0,by simp⟩
  | succ r ih =>
    obtain ⟨t,e⟩ := ih
    refine ⟨t + (1+2*L+4*t)*H L,?_⟩
    rw [show 2*(r+1)+1=2*r+1+2 by omega,pow_add,e]
    unfold H
    ring

/-- The binary digit equation for a single odd index. -/
theorem odd_digit_eq {p q : k} (h : p+q=1) {j : ℕ} (hj : Odd j) {L M : R}
    (z : 1 + D.lf p * (1+2*L)^j + D.lf q * (1+2*M)^j = 0) :
    (p*D.rd L+q*D.rd M)^2 = 1+p*q := by
  obtain ⟨c,e,c2⟩ := D.odd_carry h
  obtain ⟨l,el⟩ := odd_principal_pow hj L
  obtain ⟨m,em⟩ := odd_principal_pow hj M
  rw [el,em] at z
  have r : c + D.lf p*(L+2*l) + D.lf q*(M+2*m) = 0 := by
    apply mul_left_cancel₀ D.at_two.ne
    linear_combination z - e
  have t := congrArg D.rd r
  simp only [map_add, map_mul, map_ofNat, rd_lf, map_zero, CharTwo.two_eq_zero, zero_mul, add_zero] at t
  rw [←c2]
  congr 1
  grind

end MSW.Place
