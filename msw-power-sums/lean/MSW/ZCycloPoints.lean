module

public import MSW.ZCycloRotate

/-!
Cyclotomic residue points at three integer degrees. Swapping and cyclically
permuting the projective coordinates preserve the equations and the values.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k}
variable {x y X Y u v : R} {a b c m n d : ℤ} {t j l : ℕ}
variable {F : Type*} [Field F] {f : R →+* F}

structure Pt (D : Place R k) (a b c : ℤ) (x y : R) : Prop where
  cx : D.rd x^3=1
  cy : D.rd y^3=1
  za : ZS x y a=0
  zb : ZS x y b=0
  zc : ZS x y c=0
  nt : ∀ i : ℕ, 0 < i → x^i=1 → y^i=1 → False

theorem Pt.of_map {a b c : ℕ} (hf : Function.Injective f) (cx : D.rd x^3=1) (cy : D.rd y^3=1)
    (p : SignedExceptional a b c (f x) (f y)) : Pt D (-(a:ℤ)) b c x y := by
  have back (i : ℤ) (z : 1+(f x)^i+(f y)^i=0) : ZS x y i=0 := by
    apply hf
    rw [ZS,map_add,map_add,map_one,map_zero,zp_apply f ((D.un _).mp (nonzero cx)),
      zp_apply f ((D.un _).mp (nonzero cy))]
    exact z
  refine ⟨cx,cy,back _ ?_,back _ ?_,back _ ?_,fun i hi ex ey =>
    p.nt ⟨i,hi,by rw [←map_pow,ex,map_one],by rw [←map_pow,ey,map_one]⟩⟩
  · rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,←inv_pow,←inv_pow]
    exact p.za
  · rw [zpow_natCast,zpow_natCast]
    exact p.zb
  · rw [zpow_natCast,zpow_natCast]
    exact p.zc

theorem Pt.swap (p : Pt D a b c x y) : Pt D a b c y x :=
  ⟨p.cy,p.cx,by simpa only [ZS,add_right_comm] using p.za,by simpa only [ZS,add_right_comm] using p.zb,
    by simpa only [ZS,add_right_comm] using p.zc,fun i hi ey ex => p.nt i hi ex ey⟩

variable [CharP k 2]

theorem Pt.pair (p : Pt D a b c x y) :
    D.rd x^2=D.rd y ∧ D.rd y^2=D.rd x ∧ D.rd x*D.rd y=1 := by
  have e := reduction D p.za
  have nx := nonzero p.cx
  have ny := nonzero p.cy
  have n1 : D.rd x ≠ 1 := by
    intro h
    rw [h,one_zpow,CharTwo.add_self_eq_zero,zero_add] at e
    exact zpow_ne_zero _ ny e
  have n2 : D.rd y ≠ 1 := by
    intro h
    rw [h,one_zpow,add_right_comm,CharTwo.add_self_eq_zero,zero_add] at e
    exact zpow_ne_zero _ nx e
  have ne : D.rd x ≠ D.rd y := by
    intro h
    rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero] at e
    exact one_ne_zero e
  have a := p.cx
  have b := p.cy
  grind

theorem Pt.cycle (p : Pt D a b c x y) (f : R →+* F) (hf : Function.Injective f) (j : ℕ) :
    ∃ u v, Pt D a b c u v ∧ D.rd x=D.rd u ∧ D.rd y=D.rd v ∧ x*u=y ∧
      values j (f u) (f v)=values j (f x) (f y) := by
  obtain ⟨z,ez⟩ := isUnit_iff_dvd_one.mp ((D.un _).mp (nonzero p.cx))
  have rz : D.rd y=D.rd z := by
    apply mul_left_cancel₀ (nonzero p.cx)
    rw [p.pair.2.2,←map_mul,←ez,map_one]
  have ry : D.rd x=D.rd (y*z) := by rw [map_mul,←rz,←sq,p.pair.2.1]
  have sum (i : ℤ) (e : ZS x y i=0) : ZS (y*z) z i=0 := by
    have et : (x*z)^i=1 := by rw [←ez,zp_one]
    unfold ZS at e ⊢
    rw [zp_mul] at et ⊢
    linear_combination z^i*e-et
  have nt (i : ℕ) (hi : 0 < i) (e : (y*z)^i=1) (g : z^i=1) : False := by
    rw [mul_pow,g,mul_one] at e
    apply p.nt i hi _ e
    rw [←mul_one (x^i),←g,←mul_pow,←ez,one_pow,g]
  refine ⟨y*z,z,⟨by rw [←ry,p.cx],by rw [←rz,p.cy],sum _ p.za,sum _ p.zb,sum _ p.zc,nt⟩,
    ry,rz,by linear_combination -y*ez,?_⟩
  have nx : f x ≠ 0 := (map_ne_zero_iff f hf).mpr ((D.un _).mp (nonzero p.cx)).ne_zero
  have fz : f z=1/f x := by
    apply (eq_div_iff nx).mpr
    rw [←map_mul,mul_comm,←ez,map_one]
  rw [map_mul,fz,←mul_div_assoc,mul_one, values_swap,values_div j nx ((map_ne_zero_iff f hf).mpr ((D.un _).mp (nonzero p.cy)).ne_zero)]

end MSW.Place.ZCyclo
