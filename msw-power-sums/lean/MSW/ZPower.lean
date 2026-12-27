module
public import MSW.SignedPoint

@[expose] public section
noncomputable section
namespace MSW

/-! On units the following powers agree with group powers. Fields retain
their usual integer powers. -/
namespace Signed
scoped instance (priority := 5) ringPower {R : Type*} [CommRing R] : Pow R ℤ :=
  ⟨fun x n => if 0 ≤ n then x^n.toNat else (Ring.inverse x)^n.natAbs⟩
end Signed
open scoped Signed
variable {R : Type*} [CommRing R] {k F : Type*} [Field k] [Field F]

def ZS (x y : R) (j : ℤ) := 1+x^j+y^j

@[simp] theorem zp_nat (x : R) (n : ℕ) : x^(n:ℤ) = x^n := by
  change (if 0 ≤ (n:ℤ) then x^(n:ℤ).toNat else (Ring.inverse x)^(n:ℤ).natAbs) = _
  simp

theorem zp_neg_nat (x : R) (n : ℕ) : x^(-(n:ℤ)) = (Ring.inverse x)^n := by
  change (if 0 ≤ -(n:ℤ) then x^(-(n:ℤ)).toNat else (Ring.inverse x)^(-(n:ℤ)).natAbs) = _
  by_cases h : n=0
  · simp [h]
  rw [ite_eq_right (by omega),Int.natAbs_neg,Int.natAbs_natCast]

theorem zp_mul (x y : R) (j : ℤ) : (x*y)^j=x^j*y^j := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg j
  · simp [mul_pow]
  rw [zp_neg_nat,zp_neg_nat,zp_neg_nat,←mul_pow]
  by_cases h : IsUnit x
  · rw [Ring.inverse_mul (.inl h),mul_comm (Ring.inverse y)]
  rw [Ring.inverse_non_unit _ (fun e => h (isUnit_of_mul_isUnit_left e)),
    Ring.inverse_non_unit _ h,zero_mul]

theorem zp_val (u : Rˣ) (n : ℤ) : (u:R)^n = ↑(u^n) := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [zp_nat,zpow_natCast,Units.val_pow_eq_pow_val]
  rw [zp_neg_nat,Ring.inverse_unit,zpow_neg,←inv_zpow,zpow_natCast,Units.val_pow_eq_pow_val]

theorem zp_add {x : R} (hx : IsUnit x) (m n : ℤ) : x^(m+n)=x^m*x^n := by
  obtain ⟨u,rfl⟩ := hx
  rw [zp_val,zp_val,zp_val,zpow_add,Units.val_mul]

@[simp] theorem zp_one (j : ℤ) : (1:R)^j=1 := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg j
  · simp
  rw [zp_neg_nat,Ring.inverse_one,one_pow]

theorem zp_mul_nat (x : R) (m : ℤ) (n : ℕ) : x^(m*(n:ℤ))=(x^m)^n := by
  obtain ⟨u,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · rw [←Nat.cast_mul,zp_nat,zp_nat,pow_mul]
  rw [neg_mul,←Nat.cast_mul,zp_neg_nat,zp_neg_nat,pow_mul]

theorem zp_nat_mul (x : R) (n : ℕ) (m : ℤ) : x^((n:ℤ)*m)=(x^n)^m := by
  obtain ⟨u,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · rw [←Nat.cast_mul,zp_nat,zp_nat,pow_mul]
  rw [mul_neg,←Nat.cast_mul,zp_neg_nat,zp_neg_nat,pow_mul,Ring.inverse_pow]

theorem zp_comm (x : R) (m : ℤ) (n : ℕ) : (x^m)^n=(x^n)^m := by
  rw [←zp_mul_nat,mul_comm,zp_nat_mul]

theorem zp_apply (f : R →+* F) {x : R} (hx : IsUnit x) (m : ℤ) : f (x^m)=(f x)^m := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · rw [zp_nat,map_pow,zpow_natCast]
  rw [zp_neg_nat,map_pow,hx.map_ringInverse f,Ring.inverse_eq_inv,zpow_neg,zpow_natCast,inv_pow]

namespace Place
variable [IsDomain R] (D : Place R k)

theorem rd_zp (x : R) (m : ℤ) : D.rd (x^m)=(D.rd x)^m := by
  by_cases u : IsUnit x
  · exact zp_apply _ u _
  have h : D.rd x=0 := not_ne_iff.mp (mt (D.un _).mp u)
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · rw [zp_nat,map_pow,zpow_natCast]
  rw [zp_neg_nat,map_pow,Ring.inverse_non_unit _ u,map_zero,zpow_neg,zpow_natCast,h,←inv_pow,inv_zero]

theorem lf_zp (a : k) (m : ℤ) : D.lf (a^m)=(D.lf a)^m := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · rw [zp_nat,zpow_natCast,map_pow]
  rw [zp_neg_nat,zpow_neg,zpow_natCast,←inv_pow,map_pow]
  congr 1
  by_cases h : a=0
  · rw [h,inv_zero,map_zero,Ring.inverse_zero]
  rw [←Ring.inverse_eq_inv, (isUnit_iff_ne_zero.mpr h).map_ringInverse D.lf]

variable [CharP k 2]
theorem zsum {x y : R} {n : ℤ} (h : ZS x y n=0) : D.rd x^n+D.rd y^n=1 := by
  have e := congrArg D.rd h
  simp only [ZS,map_add,map_one,rd_zp,map_zero] at e
  grind

omit [CharP k 2] in
theorem zfirst {z : R} (hz : D.rd z=0) (m : ℤ) :
    ∃ w : R, (1+z)^m=1+(m:R)*z+z^2*w := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · rw [zp_nat,Int.cast_natCast]
    exact Below.first z n
  have u : IsUnit (1+z) := (D.un _).mp (by simp [hz])
  obtain ⟨w,e⟩ := Below.first z n
  have t : (1+z)^(-(n:ℤ))*(1+z)^n=1 := by
    rw [←zp_nat,←zp_add u,neg_add_cancel,show (0:ℤ)=↑(0:ℕ) by rfl,zp_nat,pow_zero]
  refine ⟨(1+z)^(-(n:ℤ))*((n:R)^2-w+(n:R)*z*w),?_⟩
  rw [e] at t
  push_cast
  linear_combination (1-(n:R)*z)*t

theorem zodd_cast_one {j : ℤ} (hj : Odd j) : (j:k) = 1 := by
  obtain ⟨t,rfl⟩ := hj
  simp [CharTwo.two_eq_zero]

end Place
end MSW
