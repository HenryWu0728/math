module

public import MSW.Table
public import MSW.Point

@[expose] public section
namespace MSW.Rec

variable (C : Rec)
theorem recur (n : ℕ) :
    C.tr (n+3) = C.r*C.tr (n+2) + C.s*C.tr (n+1) + C.t*C.tr n := by
  rfl

variable {F : Type*} [Field F] [CharZero F] {x y z : F}
omit [CharZero F] in
theorem formula (a : (C.r : F) = x+y+z) (b : (C.s : F) = -(x*y+x*z+y*z))
    (c : (C.t : F) = x*y*z) (n : ℕ) : (C.tr n : F) = x^n+y^n+z^n := by
  have termRec (u : F) (h : u^3 = C.r*u^2+C.s*u+C.t) (i : ℕ) :
      u^(i+3) = C.r*u^(i+2)+C.s*u^(i+1)+C.t*u^i := by
    rw [pow_add,pow_add,pow_add,h]
    ring
  have ex : x^3 = C.r*x^2+C.s*x+C.t := by rw [a,b,c]; ring
  have ey : y^3 = C.r*y^2+C.s*y+C.t := by rw [a,b,c]; ring
  have ez : z^3 = C.r*z^2+C.s*z+C.t := by rw [a,b,c]; ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => change ((3:ℤ) : F) = _; norm_num
    | 1 => simp only [pow_one]; exact a
    | 2 =>
      change ((C.r*C.r+2*C.s:ℤ) : F) = _
      push_cast
      rw [a,b]
      ring
    | i+3 =>
      rw [C.recur]
      push_cast
      rw [ih (i+2) (by omega),ih (i+1) (by omega),ih i (by omega),
        termRec _ ex,termRec _ ey,termRec _ ez]
      ring

def Represents (x y : F) : Prop :=
  ∃ t : F, (C.r : F) = t*(x+y+1) ∧ (C.s : F) = -t^2*(x*y+x+y) ∧
    (C.t : F) = t^3*(x*y)

variable {C} {a b c : ℕ}

theorem Represents.zero (h : C.Represents x y) {n : ℕ} (e : S x y n = 0) : C.tr n = 0 := by
  obtain ⟨t,l,m,r⟩ := h
  have eq := C.formula (x:=t*x) (y:=t*y) (z:=t) (by rw [l]; ring)
    (by rw [m]; ring) (by rw [r]; ring) n
  apply Int.cast_injective (α:=F)
  rw [eq,Int.cast_zero,mul_pow,mul_pow]
  unfold S at e
  linear_combination t^n*e

theorem Few.exclude (few : C.Few) (d : CKW.Degrees a b c)
    (p : Point a b c x y) (h : C.Represents x y) : False :=
  few d.ab d.bc (h.zero p.za) (h.zero p.zb) (h.zero p.zc)

theorem NonOdd.exclude (no : C.NonOdd) (d : CKW.Degrees a b c)
    (p : Point a b c x y) (h : C.Represents x y) : False := by
  have dv (n : ℕ) (e : S x y n = 0) : 2 ∣ n := by
    have hn : ¬Odd n := fun g ↦ no _ g (h.zero e)
    rw [Nat.odd_iff] at hn
    omega
  have bad := Nat.dvd_gcd (Nat.dvd_gcd (dv _ p.za) (dv _ p.zb)) (dv _ p.zc)
  rw [d.gcd] at bad
  omega

theorem positive (i : ℤ) (hi : 0 < i) (n : ℕ) : 0 < tr ⟨i,0,i^2⟩ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact (by decide : (0:ℤ) < 3)
    | 1 => exact hi
    | 2 => change 0 < i*i+2*0; simpa using mul_pos hi hi
    | j+3 =>
      rw [recur]
      simp only [zero_mul,add_zero]
      exact add_pos (mul_pos hi (ih _ (by omega))) (mul_pos (by positivity) (ih _ (by omega)))

/-- For the reflected reciprocal cubic, a two-step growth bound avoids a
discriminant argument and works entirely over the integers. -/
theorem large (k : ℤ) (hk : 7 ≤ k) (n : ℕ) : 0 < tr ⟨k,0,-k^2⟩ n := by
  let U := tr ⟨k,0,-k^2⟩
  have pos : 0 < k := by omega
  have step (j : ℕ) : U (j+3) = k*U (j+2)-k^2*U j := by
    unfold U
    rw [recur]
    simp [sub_eq_add_neg]
  have u2 : U 2 = k^2 := by change k*k+2*0 = _; ring
  have u3 : U 3 = k^2*(k-3) := by
    rw [step 0,u2]; change k*k^2-k^2*3 = _; ring
  have u4 : U 4 = k^3*(k-4) := by
    rw [step 1,u3]; change k*(k^2*(k-3))-k^2*k = _; ring
  have u5 : U 5 = k^4*(k-5) := by rw [step 2,u4,u2]; ring
  have slope (j : ℕ) : 0 < U (j+3) ∧
      2*k*U (j+3) ≤ 3*U (j+4) ∧ 2*k*U (j+4) ≤ 3*U (j+5) := by
    induction j with
    | zero =>
      change 0 < U 3 ∧ 2*k*U 3 ≤ 3*U 4 ∧ 2*k*U 4 ≤ 3*U 5
      rw [u3,u4,u5]
      refine ⟨mul_pos (by positivity) (by omega),?_,?_⟩
      · linarith only [mul_nonneg (pow_nonneg pos.le 3) (show 0 ≤ k-6 by omega)]
      · linarith only [mul_nonneg (pow_nonneg pos.le 4) (show 0 ≤ k-7 by omega)]
    | succ j ih =>
      obtain ⟨h1,h2,h3⟩ := ih
      have h4 : 0 < U (j+4) := by linarith only [h2,mul_pos (by positivity : 0 < 2*k) h1]
      have h5 : 0 < U (j+5) := by linarith only [h3,mul_pos (by positivity : 0 < 2*k) h4]
      refine ⟨h4,h3,?_⟩
      change 2*k*U (j+5) ≤ 3*U (j+3+3)
      rw [step (j+3)]
      change 2*k*U (j+5) ≤ 3*(k*U (j+5)-k^2*U (j+3))
      linarith only [mul_le_mul_of_nonneg_left h2 pos.le, h3,
        mul_nonneg (show 0 ≤ 4*k-27 by omega) h5.le]
  match n with
  | 0 => exact (by decide : (0:ℤ)<3)
  | 1 => exact pos
  | 2 => change 0 < U 2; rw [u2]; positivity
  | j+3 => exact (slope j).1
end MSW.Rec
