module

public import CKW.ProfileFinite

@[expose] public section
noncomputable section
namespace CKW.Profile
variable {F : Type*} [Field F] [CharP F 3] {a x y : F} {r L : ℕ}

omit [CharP F 3] in
private theorem compare_constants {u v D : F} (hD : D ≠ 0)
    (h : u^3 = D*v^(3*3^r)) (l : ℕ) :
    -(u⁻¹^(3^(l+1))) * D^(3^l) = -(v⁻¹^(3^(l+r+1))) := by
  have e : (u^3)⁻¹ * D = (v^(3*3^r))⁻¹ := by
    rw [h,mul_inv, mul_right_comm,inv_mul_cancel₀ hD,one_mul]
  rw [neg_mul, pow_succ',pow_mul, ← mul_pow, inv_pow,e,← inv_pow,← pow_mul]
  rw [pow_succ',pow_add,mul_assoc,mul_comm (3^r)]

/-- The cubic relation between the two initial coefficients is independent
of the first gap, once it is positive. -/
private theorem lead_relation (hr : 0<r) (hL : L=3*3^r-1)
    (ha : a^(3*3^r) = a) (hx : x=1+a) (hy : y=1-a) (nx : x ≠ 0) (ny : y ≠ 0)
    (xd : x^(1+3^r*L) = x) (xq : x^(3^r) ≠ x) (xe : x^L=1) (ye : y^L=1)
    (n1 : x ≠ 1) :
    (lead 1 (1+3^r*L) r L x y)^3 = x*y * (lead 1 L 0 (L-1) x y)^(3*3^r) := by
  have h3 : (3:F) = 0 := CharP.cast_eq_zero F 3
  let D := x*y
  have q : 3 ≤ 3^r := Nat.pow_le_pow_right (n:=3) (by decide) hr
  have hc : x^(3^r)-x = a^(3^r)-a := by rw [hx,add_pow_expChar_pow,one_pow];ring
  have hd : lead 1 (1+3^r*L) r L x y = (L:F)*D⁻¹^(3^r)*(a^(3^r)-a) := by
    simp only [lead,pow_one,xd,ite_true,hr.ne',ite_false,xq,hc,D]
  have he : lead 1 L 0 (L-1) x y = (L:F)*D⁻¹*a := by
    have dif : x⁻¹-y⁻¹ = D⁻¹*a := by
      unfold D
      field_simp
      rw [hx,hy]
      linear_combination -a*h3
    have n : 1+3^0*(L-1) = L := by simp only [pow_zero,one_mul];omega
    simp only [lead,pow_one,xe,ye,n,n1.symm,ite_false,mul_one]
    rw [mul_assoc,← dif]
    ring
  have hL3 : (L:F)^(3*3^r) = (L:F)^3 := by
    rw [mul_comm,pow_mul,← iterateFrobenius_def,map_natCast]
  have ha' : (a^(3^r)-a)^3 = a*D := by
    rw [sub_pow_expChar,← pow_mul,mul_comm (3^r),ha]
    unfold D; rw [hx,hy]; ring
  rw [hd,he,mul_pow,mul_pow,mul_pow,mul_pow,← pow_mul,mul_comm (3^r),ha,hL3,ha']
  unfold D
  ring

/-- The explicit retained pair in the equality construction in Section 7.
Set L = 3q - 1 for q = 3^r and use the two coordinates 1+a and 1-a. -/
theorem family (l r L : ℕ) (hr : 0 < r) (hL : L = 3*3^r-1)
    (root : ∃ a : F, a^(3*3^r)=a ∧ a^3≠a) :
    ∃ x y z : F, Entry 1 (1+3^r*L) L l r x y (3^r) z := by
  obtain ⟨a,ha,na⟩ := root
  let x := 1+a
  let y := 1-a
  have nx : x ≠ 0 := by
    intro h
    have e : a = -1 := by unfold x at h; linear_combination h
    apply na
    rw [e];ring
  have ny : y ≠ 0 := by
    intro h
    have e : a = 1 := by unfold y at h; linear_combination -h
    apply na
    rw [e];ring
  have n1 : x ≠ 1 := by
    intro h
    have e : a = 0 := by unfold x at h; linear_combination h
    apply na
    rw [e];ring
  have q : 3 ≤ 3^r := Nat.pow_le_pow_right (n:=3) (by decide) hr
  have xq : x^(3^r) ≠ x := by
    intro h
    unfold x at h
    rw [add_pow_expChar_pow,one_pow] at h
    rw [mul_comm,pow_mul,add_left_cancel h] at ha
    exact na ha
  have xe : x^L=1 := by
    apply mul_right_cancel₀ nx
    rw [← pow_succ,show L+1=3^(r+1) by rw [pow_succ'];omega,one_mul]
    unfold x
    rw [add_pow_expChar_pow, one_pow,pow_succ' 3 r,ha]
  have ye : y^L=1 := by
    apply mul_right_cancel₀ ny
    rw [← pow_succ,show L+1=3^(r+1) by rw [pow_succ'];omega,one_mul]
    unfold y
    rw [sub_pow_expChar_pow,one_pow,pow_succ' 3 r,ha]
  have xd : x^(1+3^r*L)=x := by
    rw [pow_add,pow_one,mul_comm (3^r),pow_mul,xe,one_pow,mul_one]
  have yd : y^(1+3^r*L)=y := by
    rw [pow_add,pow_one,mul_comm (3^r),pow_mul,ye,one_pow,mul_one]
  have h3 : (3:F) = 0 := CharP.cast_eq_zero F 3
  have sm : 1+x+y=0 := by unfold x y; linear_combination h3
  have hpos : 0 < L := by omega
  have dm : 1+3^r*L ≠ 1 := by
    have : 0 < 3^r*L := by positivity
    omega
  refine ⟨x,y,constant 1 (1+3^r*L) r L l x y,dm,by omega,nx,ny,
    by simpa only [pow_one] using sm,by rwa [xd,yd],by rw [xe,ye]; linear_combination h3,
    r,L,0,L-1,⟨by omega,by rw [one_mul]⟩,⟨by omega,?_⟩,?_,?_,rfl,?_⟩
  · rw [one_mul,pow_zero,one_mul,show 1+(L-1)=L by omega]
  · simp only [order,pow_one,xd,ite_true,xq,ite_false]
  · simp only [order,pow_one,xe,n1.symm,ite_false,mul_one]
  · unfold constant
    rw [xd,yd,xe,ye,one_mul,one_pow,mul_one]
    exact compare_constants (mul_ne_zero nx ny)
      (lead_relation hr hL ha rfl rfl nx ny xd xq xe ye n1) l

/-- For each pair of positive gaps l+1 and r, the finite test contains
a pair with h(d)=3^r, even under the CKW divisibility hypothesis. -/
theorem equality (l r : ℕ) (hr : 0<r) (root : ∃ a : F, a^(3*3^r)=a ∧ a^3≠a) :
    ∃ d e : ℕ, e = 3*3^r-1 ∧ d = 1+3^r*e ∧ ¬3 ∣ d ∧ ¬3 ∣ e ∧ 6 ∣ 1 * (d*3^(l+1)) * (e*3^(l+r+1)) ∧
      ∃ x y z : F, Entry 1 d e l r x y (3^r) z := by
  let L := 3*3^r-1
  have hq : 3 ≤ 3^r := Nat.pow_le_pow_right (n:=3) (by decide) hr
  have he : ¬3 ∣ L := by unfold L;omega
  have hd : ¬3 ∣ 1+3^r*L := by
    have := dvd_mul_of_dvd_left (dvd_pow_self 3 hr.ne') L
    omega
  have h2 : 2 ∣ L := by
    have := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=r))
    unfold L
    omega
  refine ⟨1+3^r*L,L,rfl,rfl,hd,he,?_,family l r L hr rfl root⟩
  rw [one_mul]
  exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero l)) _)
    (dvd_mul_of_dvd_left h2 _)

end CKW.Profile
