module
public import MSW.ZBelow

@[expose] public section
noncomputable section
namespace MSW.Place.Below
open scoped MSW.Signed

theorem zgap_data {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c) :
    ∃ g h i s d : ℕ, 0 < g ∧ 0 < h ∧ h < i ∧ (Odd h ∨ Odd i) ∧
      0 < s ∧ Odd d ∧ g = 2^s*d ∧ b = a+(g*h:ℕ) ∧ c = a+(g*i:ℕ) ∧
      g = (b-a).toNat.gcd (c-a).toNat := by
  rw [Int.odd_iff] at ha hb hc
  obtain ⟨g,h,i,s,d,gp,hp,hi,ho,sp,od,ged,bh,ci,eg⟩ :=
    gap_data (a:=1) (b:=(b-a).toNat+1) (c:=(c-a).toNat+1)
      (by decide) (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at eg
  exact ⟨g,h,i,s,d,gp,hp,hi,ho,sp,od,ged,by omega,by omega,eg⟩

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {x y z l : R} {a b c : ℤ} {g : ℕ}

omit [CharP k 2] [PerfectRing k 2] [CharZero R] in
theorem zpartner (ea : 1+x^a+y^a = 0) (eb : 1+x^b+y^b = 0)
    (e : D.rd x^a = D.rd x^b) : D.rd y^a = D.rd y^b := by
  linear_combination zreduce D ea - zreduce D eb - e

omit [CharP k 2] [PerfectRing k 2] in
theorem zperiod {r : k} (hr : r ≠ 0) (ab : a < b) (bc : b < c)
    (e₁ : r^a = r^b) (e₂ : r^b = r^c) (eg : g = (b-a).toNat.gcd (c-a).toNat) :
    r^g = 1 := by
  rw [eg, pow_gcd_eq_one]
  constructor
  · apply mul_left_cancel₀ (zpow_ne_zero a hr)
    rw [←zpow_natCast,←zpow_add₀ hr,Int.toNat_of_nonneg (by omega),add_sub_cancel,mul_one,e₁]
  · apply mul_left_cancel₀ (zpow_ne_zero a hr)
    rw [←zpow_natCast,←zpow_add₀ hr,Int.toNat_of_nonneg (by omega),add_sub_cancel,mul_one,e₁,e₂]

theorem zoriented (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (hz : D.rd z = 0)
    (ex : x = D.lf (D.rd x)*(1+z)) (ey : y = D.lf (D.rd y)*(1+z*l))
    (za : 1+x^a+y^a = 0) (zb : 1+x^b+y^b = 0) (zc : 1+x^c+y^c = 0)
    (e₁ : D.rd x^a = D.rd x^b) (e₂ : D.rd x^b = D.rd x^c) :
    ∃ n : ℕ, 0<n ∧ x^n = 1 ∧ y^n = 1 := by
  obtain ⟨g,h,i,s,d,gp,hp,hi,ho,sp,od,ged,bh,ci,eg⟩ := zgap_data ha hb hc ab bc
  have rx := zperiod hx ab bc e₁ e₂ eg
  have ry := zperiod hy ab bc (zpartner D za zb e₁) (zpartner D zb zc e₂) eg
  obtain ⟨j,oj,ej⟩ : ∃ j : ℕ, Odd j ∧ 1+x^(a+(g*j:ℕ))+y^(a+(g*j:ℕ)) = 0 := by
    rcases ho with o|o
    · exact ⟨h,o,by rw [← bh]; exact zb⟩
    · exact ⟨i,o,by rw [← ci]; exact zc⟩
  have dv : ¬ z^(2^s) ∣ (2:R) := by
    apply zbound D ha sp (od.mul oj) hx hy hz ex ey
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
  rw [bh,zp_add ((D.un _).mp hx),zp_add ((D.un _).mp hy),zp_nat,zp_nat,pow_mul,pow_mul,gx,gy] at zb
  rw [ci,zp_add ((D.un _).mp hx),zp_add ((D.un _).mp hy),zp_nat,zp_nat,pow_mul,pow_mul,gx,gy] at zc
  obtain ⟨uz,vz⟩ := curvature D hu hv
    (show D.rd (x^a) ≠ 0 by rw [D.rd_zp]; exact zpow_ne_zero _ hx)
    (show D.rd (y^a) ≠ 0 by rw [D.rd_zp]; exact zpow_ne_zero _ hy) za hp hi ho zb zc
  exact ⟨g,gp,by simpa [uz] using gx,by simpa [vz] using gy⟩

end MSW.Place.Below

namespace MSW.Place
open scoped MSW.Signed
open Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {a b c : ℤ}

/-- Three equal residue pairs force a common period. -/
theorem zodd_repeat (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c)
    (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : 1+x^a+y^a = 0) (zb : 1+x^b+y^b = 0) (zc : 1+x^c+y^c = 0)
    (e₁ : D.rd x^a = D.rd x^b) (e₂ : D.rd x^b = D.rd x^c) :
    ∃ n : ℕ, 0 < n ∧ x^n = 1 ∧ y^n = 1 := by
  obtain ⟨z,hz,ex⟩ := parameter D hx
  obtain ⟨w,hw,ey⟩ := parameter D hy
  rcases total D z w with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact zoriented D ha hb hc ab bc hx hy hz ex ey za zb zc e₁ e₂
  · obtain ⟨n,hn,u,v⟩ := zoriented D ha hb hc ab bc hy hx hw ey ex
      (by linear_combination za) (by linear_combination zb) (by linear_combination zc)
      (zpartner D za zb e₁) (zpartner D zb zc e₂)
    exact ⟨n,hn,v,u⟩

namespace Below

theorem zintegral_aux (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c)
    {x y z l : R} (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (hz : D.rd z = 0)
    (ex : x = D.lf (D.rd x)*(1+z)) (ey : y = D.lf (D.rd y)*(1+z*l))
    (za : 1+x^a+y^a = 0) (zb : 1+x^b+y^b = 0) (zc : 1+x^c+y^c = 0) : (2:R) ∣ z := by
  by_contra hz'
  have da := (zdirection D ha hz ex ey za).1 hz'
  have db := (zdirection D hb hz ex ey zb).1 hz'
  have dc := (zdirection D hc hz ex ey zc).1 hz'
  have ra := zreduce D za
  have rb := zreduce D zb
  have rc := zreduce D zc
  obtain ⟨n,hn,px,py⟩ := zoriented D ha hb hc ab bc hx hy hz ex ey za zb zc
    (unique ra rb da db).1 (unique rb rc db dc).1
  have h₀ : D.rd l ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at da
    exact zpow_ne_zero a hx da
  have h₁ : D.rd l ≠ 1 := by
    intro h
    rw [h,mul_one] at da
    apply one_ne_zero (α:=k)
    linear_combination ra-da
  have rx : D.rd x^n = 1 := by rw [← map_pow,px,map_one]
  have ry : D.rd y^n = 1 := by rw [← map_pow,py,map_one]
  rw [ex,mul_pow,← map_pow,rx,map_one,one_mul] at px
  rw [ey,mul_pow,← map_pow,ry,map_one,one_mul] at py
  exact hz' ((kill D hz h₀ h₁ hn px py) ▸ dvd_zero _)

end Below

/-- Integrality of both principal parts, without a coprimality hypothesis. -/
theorem zodd_integral (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c)
    (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : 1+x^a+y^a = 0) (zb : 1+x^b+y^b = 0) (zc : 1+x^c+y^c = 0) :
    (2:R) ∣ x-D.lf (D.rd x) ∧ (2:R) ∣ y-D.lf (D.rd y) := by
  obtain ⟨z,hz,ex⟩ := parameter D hx
  obtain ⟨w,hw,ey⟩ := parameter D hy
  have ⟨dz,dw⟩ : (2:R) ∣ z ∧ (2:R) ∣ w := by
    rcases total D z w with ⟨l,rfl⟩|⟨l,rfl⟩
    · have h := zintegral_aux D ha hb hc ab bc hx hy hz ex ey za zb zc
      exact ⟨h, dvd_mul_of_dvd_left h _⟩
    · have h := zintegral_aux D ha hb hc ab bc hy hx hw ey ex
        (by linear_combination za) (by linear_combination zb) (by linear_combination zc)
      exact ⟨dvd_mul_of_dvd_left h _, h⟩
  rw [show x-D.lf (D.rd x) = D.lf (D.rd x)*z by linear_combination ex,
    show y-D.lf (D.rd y) = D.lf (D.rd y)*w by linear_combination ey]
  exact ⟨dvd_mul_of_dvd_right dz _, dvd_mul_of_dvd_right dw _⟩

end MSW.Place

