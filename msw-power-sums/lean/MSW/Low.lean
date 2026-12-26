module

public import MSW.OddBase
public import MSW.Below

@[expose] public section
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {m n t : ℕ} {x y : R}

omit [PerfectRing k 2] in
theorem odd_dist (hm : Odd m) (hx : D.rd x ≠ 0) :
    D.Lo (x^m-D.lf (D.rd x^m)) t ↔ D.Lo (x-D.lf (D.rd x)) t := by
  obtain ⟨u,hu,eq⟩ := D.odd_secant (D.rd_lf (D.rd x)).symm m
  have nu : D.rd u ≠ 0 := by
    intro e
    rw [e,mul_zero,odd_cast_one hm,one_mul] at eq
    exact pow_ne_zero _ hx eq.symm
  rw [map_pow,hu]
  exact ((D.un _).mp nu).dvd_mul_right

omit [PerfectRing k 2] in
theorem odd_ex (hm : Odd m) (hx : D.rd x ≠ 0) (et : D.Ex (x-D.lf (D.rd x)) t) :
    D.Ex (x^m-D.lf (D.rd x^m)) t := by
  refine D.exact_of ((D.odd_dist hm hx).mpr et.lo) (fun h ↦ ?_)
  exact Nat.not_succ_le_self t (et.le ((D.odd_dist hm hx).mp h))

theorem depth_move (hm : Odd m) (hy : D.rd y ≠ 0) (zm : S x y m=0)
    (lt : t ≤ D.e) (et : D.Lo (x-D.lf (D.rd x)) t) : D.Lo (y-D.lf (D.rd y)) t := by
  apply (D.odd_dist hm hy).mp
  apply D.same.mp
  have e : 1+D.tr t x^m + D.tr t y^m = 0 := by simpa [S] using congrArg (D.tr t) zm
  rw [et.eq,D.to_co lt,← map_pow] at e
  have a := congrArg (D.co lt) (Below.reduce D (x:=x) (y:=y) (a:=m) zm)
  rw [map_add,map_add,map_one,map_zero] at a
  rw [map_pow,D.to_co lt]
  linear_combination e-a

theorem low_pair (hm : Odd m) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : S x y m=0)
    (h : ¬ (2:R) ∣ x-D.lf (D.rd x)) :
    ∃ t, 0<t ∧ t<D.e ∧ D.Ex (x-D.lf (D.rd x)) t ∧ D.Ex (y-D.lf (D.rd y)) t := by
  obtain ⟨t,et⟩ := D.at_some (show x-D.lf (D.rd x) ≠ 0 from fun e ↦ h (e ▸ dvd_zero _))
  have lt : t < D.e := lt_of_not_ge (fun he ↦ h (D.at_two.dvd (et.lo.down he)))
  refine ⟨t,et.le (D.small (by simp)),lt,et,D.exact_of (D.depth_move hm hy zm lt.le et.lo) ?_⟩
  intro ee
  exact Nat.not_succ_le_self t (et.le (D.depth_move hm hx (x:=y)
    (by simpa only [S,add_right_comm] using zm) lt ee))

theorem even_cyclo (hn : Even n) (zn : S x y n=0)
    (ux : (2:R) ∣ x-D.lf (D.rd x)) (uy : (2:R) ∣ y-D.lf (D.rd y)) :
    1+D.rd x^n*D.rd y^n=0 := by
  obtain ⟨j,rfl⟩ := even_iff_two_dvd.mp hn
  have r : 1+D.rd x^j+D.rd y^j = 0 := by
    apply eq_zero_of_pow_eq_zero (n:=2)
    rw [add_sq,add_sq,show (2:k) = 0 from CharTwo.two_eq_zero]
    have h := Below.reduce D (x:=x) (y:=y) (a:=2*j) zn
    rw [Nat.mul_comm,pow_mul,pow_mul] at h
    simpa [add_assoc] using h
  have dv : (2:R) ∣ S x y j := by
    apply D.at_two.dvd
    apply D.vanish.mp
    rw [S,map_add,map_add,map_one,map_pow,map_pow,
      (D.same.mpr ((D.at_two.lo : D.π^D.e ∣ (2:R)).trans ux)),(D.same.mpr ((D.at_two.lo : D.π^D.e ∣ (2:R)).trans uy)),D.to_co le_rfl,D.to_co le_rfl]
    simpa using congrArg D.C r
  obtain ⟨z,hz⟩ := dv
  have eq : x^j+y^j+x^j*y^j = 2*z^2 := by
    apply mul_left_cancel₀ D.at_two.ne
    unfold S at zn hz
    rw [Nat.mul_comm,pow_mul,pow_mul] at zn
    linear_combination (1+x^j+y^j+2*z)*hz - zn
  have h := congrArg D.rd eq
  simp only [map_add,map_mul,map_pow,map_ofNat,CharTwo.two_eq_zero,zero_mul] at h
  have g : D.rd x^j*D.rd y^j = 1 := by linear_combination h-r
  rw [Nat.mul_comm,pow_mul,pow_mul,← mul_pow,g,one_pow,CharTwo.add_self_eq_zero]

theorem low_even (hm : Odd m) (hn : Even n) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (zn : S x y n=0) (nc : 1+D.rd x^n*D.rd y^n ≠ 0) :
    ∃ t, 0<t ∧ t<D.e ∧ D.Ex (x-D.lf (D.rd x)) t ∧ D.Ex (y-D.lf (D.rd y)) t := by
  apply D.low_pair hm hx hy zm
  intro ux
  exact nc (D.even_cyclo hn zn ux (D.at_two.dvd
    (D.depth_move hm hy zm le_rfl ((D.at_two.lo : D.π^D.e ∣ (2:R)).trans ux))))

end MSW.Place
