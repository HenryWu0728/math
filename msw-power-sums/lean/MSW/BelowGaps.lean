module

public import MSW.BelowBound

@[expose] public section

/-! From residues repeated at three odd exponents to a common period. -/
noncomputable section
namespace MSW.Place.Below

theorem gap_data {a b c : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c) :
    ∃ g h i s d : ℕ, 0 < g ∧ 0 < h ∧ h < i ∧ (Odd h ∨ Odd i) ∧
      0 < s ∧ Odd d ∧ g = 2^s*d ∧ b = a+g*h ∧ c = a+g*i ∧
      g = (b-a).gcd (c-a) := by
  let g := (b-a).gcd (c-a)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨h,eh⟩ := Nat.gcd_dvd_left (b-a) (c-a)
  obtain ⟨i,ei⟩ := Nat.gcd_dvd_right (b-a) (c-a)
  change b-a = g*h at eh
  change c-a = g*i at ei
  have hp : 0 < h := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at eh; omega)
  have hi : h < i := lt_of_mul_lt_mul_left (by omega : g*h < g*i) (by omega)
  have ho : Odd h ∨ Odd i := by
    by_contra! no
    obtain ⟨nh,ni⟩ := no
    have dh := even_iff_two_dvd.mp nh
    have di := even_iff_two_dvd.mp ni
    have dg : g*2 ∣ g := Nat.dvd_gcd (by rw [eh]; exact mul_dvd_mul_left _ dh)
      (by rw [ei]; exact mul_dvd_mul_left _ di)
    have := Nat.le_of_dvd gp dg
    omega
  obtain ⟨s,d,nd,ed⟩ := Nat.exists_eq_pow_mul_and_not_dvd gp.ne' 2 (by decide)
  have od : Odd d := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp nd)
  have sp : 0 < s := by
    rw [Nat.odd_iff] at ha hb hc
    have dg : 2 ∣ g := Nat.dvd_gcd (by omega) (by omega)
    by_contra! ns
    rw [ed,show s = 0 by omega,pow_zero,one_mul] at dg
    exact nd dg
  exact ⟨g,h,i,s,d,gp,hp,hi,ho,sp,od,ed,by omega,by omega,rfl⟩

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {x y z l : R} {a b c g : ℕ}

omit [CharP k 2] [PerfectRing k 2] [CharZero R] in
theorem partner (ea : 1+x^a+y^a = 0) (eb : 1+x^b+y^b = 0)
    (e : D.rd x^a = D.rd x^b) : D.rd y^a = D.rd y^b := by
  linear_combination reduce D ea - reduce D eb - e

omit [CharP k 2] [PerfectRing k 2] in
theorem period {r : k} (hr : r ≠ 0) (ab : a < b) (bc : b < c)
    (e₁ : r^a = r^b) (e₂ : r^b = r^c) (eg : g = (b-a).gcd (c-a)) :
    r^g = 1 := by
  rw [eg, pow_gcd_eq_one]
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero a hr)
    rw [← pow_add,Nat.add_sub_of_le ab.le,mul_one,e₁]
  · apply mul_left_cancel₀ (pow_ne_zero a hr)
    rw [← pow_add,Nat.add_sub_of_le (ab.trans bc).le,mul_one,e₁,e₂]

theorem oriented (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (hz : D.rd z = 0)
    (ex : x = D.lf (D.rd x)*(1+z)) (ey : y = D.lf (D.rd y)*(1+z*l))
    (za : 1+x^a+y^a = 0) (zb : 1+x^b+y^b = 0) (zc : 1+x^c+y^c = 0)
    (e₁ : D.rd x^a = D.rd x^b) (e₂ : D.rd x^b = D.rd x^c) :
    ∃ n : ℕ, 0<n ∧ x^n = 1 ∧ y^n = 1 := by
  obtain ⟨g,h,i,s,d,gp,hp,hi,ho,sp,od,ged,bh,ci,eg⟩ := gap_data ha hb hc ab bc
  have rx := period hx ab bc e₁ e₂ eg
  have ry := period hy ab bc (partner D za zb e₁) (partner D zb zc e₂) eg
  obtain ⟨j,oj,ej⟩ : ∃ j : ℕ, Odd j ∧ 1+x^(a+g*j)+y^(a+g*j) = 0 := by
    rcases ho with o|o
    · exact ⟨h,o,by rw [← bh]; exact zb⟩
    · exact ⟨i,o,by rw [← ci]; exact zc⟩
  have dv : ¬ z^(2^s) ∣ (2:R) := by
    apply bound D ha sp (od.mul oj) hx hy hz ex ey
    · rw [← mul_assoc,← ged,pow_mul,rx,one_pow]
    · rw [← mul_assoc,← ged,pow_mul,ry,one_pow]
    · exact za
    · rw [← mul_assoc,← ged]; exact ej
  obtain ⟨u,hu,eu⟩ := deep D (m:=d) hz dv 1
  obtain ⟨v,hv,ev⟩ := deep D (m:=d) hz dv l
  rw [mul_one, ← ged] at eu
  rw [← ged] at ev
  have gx : x^g = 1+2*u := by rw [ex,mul_pow,← map_pow,rx,map_one,one_mul,eu]
  have gy : y^g = 1+2*v := by rw [ey,mul_pow,← map_pow,ry,map_one,one_mul,ev]
  rw [bh,pow_add,pow_add,pow_mul,pow_mul,gx,gy] at zb
  rw [ci,pow_add,pow_add,pow_mul,pow_mul,gx,gy] at zc
  obtain ⟨uz,vz⟩ := curvature D hu hv
    (show D.rd (x^a) ≠ 0 by rw [map_pow]; exact pow_ne_zero _ hx)
    (show D.rd (y^a) ≠ 0 by rw [map_pow]; exact pow_ne_zero _ hy) za hp hi ho zb zc
  exact ⟨g,gp,by simpa [uz] using gx,by simpa [vz] using gy⟩

end MSW.Place.Below
