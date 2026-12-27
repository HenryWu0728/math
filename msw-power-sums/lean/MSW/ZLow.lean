module

public import MSW.ZSecant

@[expose] public section
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {m n : ℤ} {t : ℕ} {x y : R}

omit [PerfectRing k 2] in
theorem zodd_dist (hm : Odd m) (hx : D.rd x ≠ 0) :
    D.Lo (x^m-D.lf (D.rd x^m)) t ↔ D.Lo (x-D.lf (D.rd x)) t := by
  obtain ⟨u,hu,eq⟩ := D.zodd_secant (D.rd_lf (D.rd x)).symm m
  have nu : D.rd u ≠ 0 := by
    intro e
    rw [e,mul_zero,zodd_cast_one hm,one_mul] at eq
    exact zpow_ne_zero _ hx eq.symm
  rw [D.lf_zp,hu]
  exact ((D.un _).mp nu).dvd_mul_right

omit [PerfectRing k 2] in
theorem zodd_ex (hm : Odd m) (hx : D.rd x ≠ 0) (et : D.Ex (x-D.lf (D.rd x)) t) :
    D.Ex (x^m-D.lf (D.rd x^m)) t := by
  refine D.exact_of ((D.zodd_dist hm hx).mpr et.lo) (fun h ↦ ?_)
  exact Nat.not_succ_le_self t (et.le ((D.zodd_dist hm hx).mp h))

theorem zdepth_move (hm : Odd m) (hy : D.rd y ≠ 0) (zm : ZS x y m=0)
    (lt : t ≤ D.e) (et : D.Lo (x-D.lf (D.rd x)) t) : D.Lo (y-D.lf (D.rd y)) t := by
  apply (D.zodd_dist hm hy).mp
  have p := D.zsum zm
  have h : D.Lo (1+D.lf (D.rd x^m)+D.lf (D.rd y^m)) D.e := by
    apply D.vanish.mp
    rw [map_add,map_add,map_one,D.to_co le_rfl,D.to_co le_rfl,add_assoc,←map_add,p,map_one,
      CharTwo.add_self_eq_zero]
  obtain ⟨u,e,_⟩ := D.zodd_secant (D.rd_lf (D.rd x)).symm m
  rw [← D.lf_zp] at e
  exact ((et.right u).add (h.down lt)).neg.as_eq (by unfold ZS at zm;linear_combination e-zm)

theorem zlow_pair (hm : Odd m) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : ZS x y m=0)
    (h : ¬ (2:R) ∣ x-D.lf (D.rd x)) :
    ∃ t, 0<t ∧ t<D.e ∧ D.Ex (x-D.lf (D.rd x)) t ∧ D.Ex (y-D.lf (D.rd y)) t := by
  obtain ⟨t,et⟩ := D.at_some (show x-D.lf (D.rd x) ≠ 0 from fun e ↦ h (e ▸ dvd_zero _))
  have lt : t < D.e := lt_of_not_ge (fun he ↦ h (D.at_two.dvd (et.lo.down he)))
  refine ⟨t,et.le (D.small (by simp)),lt,et,D.exact_of (D.zdepth_move hm hy zm lt.le et.lo) ?_⟩
  intro ee
  exact Nat.not_succ_le_self t (et.le (D.zdepth_move hm hx (x:=y)
    (by simpa only [ZS,add_right_comm] using zm) lt ee))

theorem zeven_cyclo (hn : Even n) (zn : ZS x y n=0)
    (ux : (2:R) ∣ x-D.lf (D.rd x)) (uy : (2:R) ∣ y-D.lf (D.rd y)) :
    1+D.rd x^n*D.rd y^n=0 := by
  obtain ⟨j,rfl⟩ := even_iff_two_dvd.mp hn
  have r : 1+D.rd x^j+D.rd y^j = 0 := by
    apply eq_zero_of_pow_eq_zero (n:=2)
    rw [add_sq,add_sq,show (2:k) = 0 from CharTwo.two_eq_zero]
    have h : 1+D.rd x^(2*j)+D.rd y^(2*j)=0 := by simpa only [ZS,map_add,map_one,D.rd_zp,map_zero] using congrArg D.rd zn
    rw [mul_comm (2:ℤ),zpow_mul,zpow_mul, zpow_ofNat,zpow_ofNat] at h
    simpa [add_assoc] using h
  have dv : (2:R) ∣ ZS x y j := by
    obtain ⟨u,eu,_⟩ := D.zodd_secant (D.rd_lf (D.rd x)).symm j
    obtain ⟨v,ev,_⟩ := D.zodd_secant (D.rd_lf (D.rd y)).symm j
    rw [←D.lf_zp] at eu ev
    have lo : (2:R) ∣ 1+D.lf (D.rd x^j)+D.lf (D.rd y^j) := by
      apply D.at_two.dvd
      apply D.vanish.mp
      rw [map_add,map_add,map_one,D.to_co le_rfl,D.to_co le_rfl,
        ←map_one (D.co (le_refl D.e)),←map_add,←map_add,r,map_zero]
    convert dvd_add (dvd_add lo (dvd_mul_of_dvd_left ux u)) (dvd_mul_of_dvd_left uy v) using 1
    unfold ZS; linear_combination eu+ev
  obtain ⟨z,hz⟩ := dv
  have eq : x^j+y^j+x^j*y^j = 2*z^2 := by
    apply mul_left_cancel₀ D.at_two.ne
    unfold ZS at zn hz
    rw [mul_comm (2:ℤ),show x^(j*2)=(x^j)^2 from zp_mul_nat x j 2,show y^(j*2)=(y^j)^2 from zp_mul_nat y j 2] at zn
    linear_combination (1+x^j+y^j+2*z)*hz - zn
  have h := congrArg D.rd eq
  simp only [map_add,map_mul,rd_zp,map_ofNat,CharTwo.two_eq_zero,zero_mul] at h
  have g : D.rd x^j*D.rd y^j = 1 := by linear_combination h-r
  rw [mul_comm (2:ℤ),zpow_mul,zpow_mul,zpow_ofNat,zpow_ofNat,← mul_pow,g,one_pow,CharTwo.add_self_eq_zero]

theorem zlow_even (hm : Odd m) (hn : Even n) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (zn : ZS x y n=0) (nc : 1+D.rd x^n*D.rd y^n ≠ 0) :
    ∃ t, 0<t ∧ t<D.e ∧ D.Ex (x-D.lf (D.rd x)) t ∧ D.Ex (y-D.lf (D.rd y)) t := by
  apply D.zlow_pair hm hx hy zm
  intro ux
  exact nc (D.zeven_cyclo hn zn ux (D.at_two.dvd
    (D.zdepth_move hm hy zm le_rfl ((D.at_two.lo : D.π^D.e ∣ (2:R)).trans ux))))

end MSW.Place

