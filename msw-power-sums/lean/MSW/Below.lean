module

public import MSW.BelowGaps
public import MSW.BelowTorsion

@[expose] public section

/-!
For three odd degrees on the unit torus, the coordinates agree with their
Teichmüller representatives modulo 2. In fact, below that threshold the
principal parts would have a common direction forcing equal residue pairs.
The common period obtained by the curvature argument rules this out.
-/
noncomputable section
namespace MSW.Place
open Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {a b c : ℕ}

/-- Three equal residue pairs force a common period. -/
theorem odd_repeat (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c)
    (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : 1+x^a+y^a = 0) (zb : 1+x^b+y^b = 0) (zc : 1+x^c+y^c = 0)
    (e₁ : D.rd x^a = D.rd x^b) (e₂ : D.rd x^b = D.rd x^c) :
    ∃ n : ℕ, 0 < n ∧ x^n = 1 ∧ y^n = 1 := by
  obtain ⟨z,hz,ex⟩ := parameter D hx
  obtain ⟨w,hw,ey⟩ := parameter D hy
  rcases total D z w with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact oriented D ha hb hc ab bc hx hy hz ex ey za zb zc e₁ e₂
  · obtain ⟨n,hn,u,v⟩ := oriented D ha hb hc ab bc hy hx hw ey ex
      (by linear_combination za) (by linear_combination zb) (by linear_combination zc)
      (partner D za zb e₁) (partner D zb zc e₂)
    exact ⟨n,hn,v,u⟩

namespace Below

theorem integral_aux (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c)
    {x y z l : R} (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (hz : D.rd z = 0)
    (ex : x = D.lf (D.rd x)*(1+z)) (ey : y = D.lf (D.rd y)*(1+z*l))
    (za : 1+x^a+y^a = 0) (zb : 1+x^b+y^b = 0) (zc : 1+x^c+y^c = 0) : (2:R) ∣ z := by
  by_contra hz'
  have da := (direction D ha hz ex ey za).1 hz'
  have db := (direction D hb hz ex ey zb).1 hz'
  have dc := (direction D hc hz ex ey zc).1 hz'
  have ra := reduce D za
  have rb := reduce D zb
  have rc := reduce D zc
  obtain ⟨n,hn,px,py⟩ := oriented D ha hb hc ab bc hx hy hz ex ey za zb zc
    (unique ra rb da db).1 (unique rb rc db dc).1
  have h₀ : D.rd l ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at da
    exact pow_ne_zero a hx da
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
theorem odd_integral (ha : Odd a) (hb : Odd b) (hc : Odd c) (ab : a < b) (bc : b < c)
    (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : 1+x^a+y^a = 0) (zb : 1+x^b+y^b = 0) (zc : 1+x^c+y^c = 0) :
    (2:R) ∣ x-D.lf (D.rd x) ∧ (2:R) ∣ y-D.lf (D.rd y) := by
  obtain ⟨z,hz,ex⟩ := parameter D hx
  obtain ⟨w,hw,ey⟩ := parameter D hy
  have ⟨dz,dw⟩ : (2:R) ∣ z ∧ (2:R) ∣ w := by
    rcases total D z w with ⟨l,rfl⟩|⟨l,rfl⟩
    · have h := integral_aux D ha hb hc ab bc hx hy hz ex ey za zb zc
      exact ⟨h, dvd_mul_of_dvd_left h _⟩
    · have h := integral_aux D ha hb hc ab bc hy hx hw ey ex
        (by linear_combination za) (by linear_combination zb) (by linear_combination zc)
      exact ⟨dvd_mul_of_dvd_left h _, h⟩
  rw [show x-D.lf (D.rd x) = D.lf (D.rd x)*z by linear_combination ex,
    show y-D.lf (D.rd y) = D.lf (D.rd y)*w by linear_combination ey]
  exact ⟨dvd_mul_of_dvd_right dz _, dvd_mul_of_dvd_right dw _⟩

end MSW.Place
