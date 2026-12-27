module

public import MSW.ZPower

@[expose] public section

/-! # Binary digits and normalized finite differences for signed powers -/

noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]

include D in
theorem ztwo_unit (L : R) : IsUnit (1+2*L) := by
  apply (D.un _).mp
  simp [map_ofNat,CharTwo.two_eq_zero]

include D in
theorem zodd_principal_pow {j : ℤ} (hj : Odd j) (L : R) :
    ∃ t, (1+2*L)^j = 1+2*L+4*t := by
  obtain ⟨r,rfl⟩ := hj
  obtain ⟨u,e⟩ := D.zfirst (z:=2*L) (by simp [map_ofNat, CharTwo.two_eq_zero]) (2*r+1)
  refine ⟨r*L + L^2*u,?_⟩
  rw [e]
  push_cast
  ring

include D in
private theorem zfour_unit (h : R) : IsUnit (1+4*h) := by
  rw [show 1+4*h=1+2*(2*h) by ring]
  exact D.ztwo_unit _

include D in
theorem normalized_zpow (h : R) (r : ℤ) :
    ∃ t, (1+4*h)^r = 1+4*r*(h+2*((r:R)-1)*h^2+8*t) := by
  rcases Int.natAbs_eq r with e|e
  · rw [e,zp_nat,Int.cast_natCast]
    exact D.normalized_pow h _
  have hu := D.zfour_unit h
  obtain ⟨u,f⟩ := D.normalized_pow h r.natAbs
  let b := h-2*((r.natAbs:R)+1)*h^2
  let a := u+2*(r.natAbs:R)*(h^3+((r.natAbs:R)^2-1)*h^4-2*u*b)
  obtain ⟨v,g⟩ := (show (1+4*h)^r.natAbs ∣ a from (hu.pow _).dvd)
  refine ⟨v,?_⟩
  apply (hu.pow r.natAbs).mul_left_cancel
  have tor : (1+4*h)^r.natAbs * (1+4*h)^r=1 := by
    rw [← zp_nat,← zp_add hu,show (r.natAbs:ℤ)+r=0 by omega]
    exact zp_nat (1+4*h) 0 |>.trans (pow_zero _)
  have er : (r:R) = -(r.natAbs:R) := by
    have h := congrArg (fun n:ℤ => (n:R)) e
    simpa only [Int.cast_neg,Int.cast_natCast] using h
  rw [tor,er]
  unfold a b at g
  rw [f] at g ⊢
  linear_combination -32*(r.natAbs:R)*g

omit [IsDomain R] in
theorem zpow_twice (x : R) (j : ℤ) : x^(2*j)=(x^2)^j := zp_nat_mul x 2 j

include D in
theorem zpow_odd (L : R) (j : ℤ) : (1+2*L)^(2*j+1)=(1+4*H L)^j*(1+2*L) := by
  rw [zp_add (D.ztwo_unit _), zpow_twice,
    show (1+2*L)^2=1+4*H L by unfold H; ring]
  rw [show (1+2*L)^(1:ℤ)=1+2*L from (zp_nat _ 1).trans (pow_one _)]

include D in
private theorem zodd_increment (L : R) (j r : ℤ) :
    ∃ t, (1+2*L)^(2*j+1+2*r) - (1+2*L)^(2*j+1) =
      4*r*((1+2*L)*H L + 2*(2*j+(r:R)-1)*((1+2*L)*(H L)^2)+8*t) := by
  obtain ⟨u,e⟩ := D.normalized_zpow (H L) j
  obtain ⟨v,f⟩ := D.normalized_zpow (H L) r
  have a : (1+2*L)^2 = 1+4*H L := by unfold H; ring
  let b := (j:R)*(((j:R)-1)*(H L)^2+4*u)
  have c : (1+2*L)^(2*j+1) = (1+2*L)*(1+4*j*H L+8*b) := by
    rw [D.zpow_odd,e]
    unfold b
    ring
  refine ⟨(1+2*L)*(v + j*H L*((r-1)*(H L)^2+4*v) +
    b*(H L + 2*((r:R)-1)*(H L)^2+8*v)),?_⟩
  rw [zp_add (D.ztwo_unit _),c,zpow_twice,a,f]
  ring

def zoddF (A B L M : R) (j : ℤ) :=
  1+A^2*(1+2*L)^j+B^2*(1+2*M)^j
include D in
theorem zodd_difference (A B L M : R) (j r : ℤ) :
    ∃ t, zoddF A B L M (2*j+1+2*r) - zoddF A B L M (2*j+1) =
      4*r*(oddK A B L M+2*(2*j+(r:R)-1)*oddJ A B L M+8*t) := by
  obtain ⟨u,e⟩ := D.zodd_increment L j r
  obtain ⟨v,f⟩ := D.zodd_increment M j r
  refine ⟨A^2*u+B^2*v,?_⟩
  unfold zoddF oddK oddJ
  linear_combination A^2*e+B^2*f

include D in
private theorem zodd_translate (A B L M : R) (q : ℤ) (t : R)
    (e : oddK A B L M = 2*q*oddJ A B L M+8*t) {i : ℤ} (hi : Odd i) :
    ∃ (s : ℤ) (v : R), zoddF A B L M i - zoddF A B L M 1 = 8*s*oddJ A B L M + 32*v := by
  obtain ⟨j,rfl⟩ := hi
  obtain ⟨u,f⟩ := D.zodd_difference A B L M 0 j
  rw [mul_zero,zero_add,add_comm 1, e] at f
  refine ⟨(j:ℤ)*(q+j-1),j*(t+u),?_⟩
  push_cast
  linear_combination f

include D in
theorem zodd_repeat_expansion [CharZero R] (A B L M : R) {i j : ℤ} (hi : Odd i) (hj : Odd j)
    (ij : i < j) (zi : zoddF A B L M i = 0) (zj : zoddF A B L M j = 0) :
    D.rd (oddK A B L M) = 0 ∧
    ∀ n : ℤ, Odd n → ∃ (s : ℤ) (v : R), zoddF A B L M n = 8*s*oddJ A B L M + 32*v := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  let r := b-a
  have jr : j = 2*a+1+2*r := by unfold r; omega
  have rn : (r:R) ≠ 0 := Int.cast_ne_zero.mpr (by unfold r; omega)
  obtain ⟨u,e⟩ := D.zodd_difference A B L M a r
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
  obtain ⟨s,v,g⟩ := D.zodd_translate A B L M q (-u) eq hn
  obtain ⟨p,w,f⟩ := D.zodd_translate A B L M q (-u) eq (show Odd i from ⟨a,ha⟩)
  refine ⟨s-p,v-w,?_⟩
  push_cast
  linear_combination g - f + zi

omit [CharP k 2] in
theorem zodd_subst {x y L M : R}
    (ex : x=D.lf (D.rd x)*(1+2*L)) (ey : y=D.lf (D.rd y)*(1+2*M))
    {i : ℤ} (z : ZS x y i = 0) :
    1+D.lf (D.rd x ^ i)*(1+2*L)^i+D.lf (D.rd y ^ i)*(1+2*M)^i = 0 := by
  unfold ZS at z
  rw [ex,ey,zp_mul,zp_mul] at z
  rw [D.lf_zp,D.lf_zp]
  exact z

variable [PerfectRing k 2]

/-- The binary digit equation for a single odd index. -/
theorem zodd_digit_eq {p q : k} (h : p+q=1) {j : ℤ} (hj : Odd j) {L M : R}
    (z : 1 + D.lf p * (1+2*L)^j + D.lf q * (1+2*M)^j = 0) :
    (p*D.rd L+q*D.rd M)^2 = 1+p*q := by
  obtain ⟨c,e,c2⟩ := D.odd_carry h
  obtain ⟨l,el⟩ := D.zodd_principal_pow hj L
  obtain ⟨m,em⟩ := D.zodd_principal_pow hj M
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
