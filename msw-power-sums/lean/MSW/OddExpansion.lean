module

public import MSW.OddBase

@[expose] public section

/-!
Second-digit obstruction for two indices with the same residue pair.
We use an exact finite power expansion, keeping the factor 4r of each
increment even when r is highly divisible by 2.
-/
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R]

private theorem pow32 (h : R) (r : ℕ) :
    ∃ t, (1+4*h)^r = 1+4*r*h+8*r*((r:R)-1)*h^2+32*t := by
  induction r with
  | zero => exact ⟨0,by simp⟩
  | succ r ih =>
    obtain ⟨t,e⟩ := ih
    refine ⟨(r:R)*(r-1)*h^3 + t*(1+4*h),?_⟩
    rw [pow_succ,e,Nat.cast_succ]
    ring

variable [IsDomain R] [Field k] (D : Place R k) [CharP k 2]

include D in
theorem normalized_pow (h : R) (r : ℕ) :
    ∃ t, (1+4*h)^r = 1+4*r*(h+2*((r:R)-1)*h^2+8*t) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases z : r=0
    · subst r; exact ⟨0,by simp⟩
    rcases Nat.even_or_odd r with ⟨s,rfl⟩|hr
    · obtain ⟨t,e⟩ := ih s (by omega)
      let b := ((s:R)-1)*h^2+4*t
      refine ⟨t+s*(h*b+b^2),?_⟩
      rw [pow_add,e,Nat.cast_add]
      unfold b
      ring
    · obtain ⟨t,e⟩ := pow32 h r
      have unit : IsUnit (r:R) := (D.un _).mp (by rw [map_natCast,odd_cast_one hr]; exact one_ne_zero)
      obtain ⟨v,rfl⟩ := (show (r:R) ∣ t from unit.dvd)
      exact ⟨v, by rw [e]; ring⟩

include D in
private theorem odd_increment (L : R) (j r : ℕ) :
    ∃ t, (1+2*L)^(2*j+1+2*r) - (1+2*L)^(2*j+1) =
      4*r*((1+2*L)*H L + 2*(2*j+(r:R)-1)*((1+2*L)*(H L)^2)+8*t) := by
  obtain ⟨u,e⟩ := D.normalized_pow (H L) j
  obtain ⟨v,f⟩ := D.normalized_pow (H L) r
  have a : (1+2*L)^2 = 1+4*H L := by unfold H; ring
  let b := (j:R)*(((j:R)-1)*(H L)^2+4*u)
  have c : (1+2*L)^(2*j+1) = (1+2*L)*(1+4*j*H L+8*b) := by
    rw [pow_succ,pow_mul,a,e]
    unfold b
    ring
  refine ⟨(1+2*L)*(v + j*H L*((r-1)*(H L)^2+4*v) +
    b*(H L + 2*((r:R)-1)*(H L)^2+8*v)),?_⟩
  rw [pow_add,c,pow_mul,a,f]
  ring

def oddF (A B L M : R) (j : ℕ) :=
  1+A^2*(1+2*L)^j+B^2*(1+2*M)^j
def oddK (A B L M : R) :=
  A^2*((1+2*L)*H L) + B^2*((1+2*M)*H M)
def oddJ (A B L M : R) :=
  A^2*((1+2*L)*(H L)^2) + B^2*((1+2*M)*(H M)^2)

include D in
theorem odd_difference (A B L M : R) (j r : ℕ) :
    ∃ t, oddF A B L M (2*j+1+2*r) - oddF A B L M (2*j+1) =
      4*r*(oddK A B L M+2*(2*j+(r:R)-1)*oddJ A B L M+8*t) := by
  obtain ⟨u,e⟩ := D.odd_increment L j r
  obtain ⟨v,f⟩ := D.odd_increment M j r
  refine ⟨A^2*u+B^2*v,?_⟩
  unfold oddF oddK oddJ
  linear_combination A^2*e+B^2*f

include D in
private theorem odd_translate (A B L M : R) (q : ℤ) (t : R)
    (e : oddK A B L M = 2*q*oddJ A B L M+8*t) {i : ℕ} (hi : Odd i) :
    ∃ (s : ℤ) (v : R), oddF A B L M i - oddF A B L M 1 = 8*s*oddJ A B L M + 32*v := by
  obtain ⟨j,rfl⟩ := hi
  obtain ⟨u,f⟩ := D.odd_difference A B L M 0 j
  rw [Nat.mul_zero,Nat.zero_add,Nat.add_comm 1, e] at f
  refine ⟨(j:ℤ)*(q+j-1),j*(t+u),?_⟩
  push_cast
  linear_combination f

include D in
theorem odd_repeat_expansion [CharZero R] (A B L M : R) {i j : ℕ} (hi : Odd i) (hj : Odd j)
    (ij : i < j) (zi : oddF A B L M i = 0) (zj : oddF A B L M j = 0) :
    D.rd (oddK A B L M) = 0 ∧
    ∀ n : ℕ, Odd n → ∃ (s : ℤ) (v : R), oddF A B L M n = 8*s*oddJ A B L M + 32*v := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  let r := b-a
  have jr : j = 2*a+1+2*r := by unfold r; omega
  have rn : (r:R) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold r; omega)
  obtain ⟨u,e⟩ := D.odd_difference A B L M a r
  rw [←jr, ←ha,zj,zi,sub_self] at e
  have en := (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (by norm_num) rn)
  let q := (1:ℤ)-2*a-r
  have eq : oddK A B L M = 2*q*oddJ A B L M+8*(-u) := by
    unfold q
    push_cast
    linear_combination en
  constructor
  · rw [eq, map_add, map_mul, map_mul, map_mul, map_ofNat, map_ofNat]
    have h8 : (8:k) = 0 := by grind
    rw [CharTwo.two_eq_zero,h8]
    simp
  intro n hn
  obtain ⟨s,v,g⟩ := D.odd_translate A B L M q (-u) eq hn
  obtain ⟨p,w,f⟩ := D.odd_translate A B L M q (-u) eq (show Odd i from ⟨a,ha⟩)
  refine ⟨s-p,v-w,?_⟩
  push_cast
  linear_combination g - f + zi

end MSW.Place
