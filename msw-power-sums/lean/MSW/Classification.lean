module

public import MSW.Triangle

@[expose] public section
noncomputable section
namespace MSW
variable {a b c : ℕ} {x y z : ℂ}

/-- The projective classes in Conjecture 12, expressed in homogeneous coordinates. -/
def Listed (a b c : ℕ) (x y z : ℂ) : Prop :=
  (¬ 2 ∣ a*b*c ∧ ((x = 0 ∧ y+z = 0) ∨ (y = 0 ∧ x+z = 0) ∨ (z = 0 ∧ x+y = 0))) ∨
  (¬ 3 ∣ a*b*c ∧ ∃ ω : ℂ, ω^3 = 1 ∧ ω ≠ 1 ∧ x = z*ω ∧ y = z*ω^2)

theorem axis (d : CKW.Degrees a b c) (nz : x ≠ 0 ∨ y ≠ 0)
    (e1 : x^a+y^a=0) (e2 : x^b+y^b=0) (e3 : x^c+y^c=0) :
    ¬ 2 ∣ a*b*c ∧ x+y = 0 := by
  have hy : y ≠ 0 := by
    intro h
    rw [h,zero_pow d.ap.ne',add_zero] at e1
    exact nz.elim (fun hx ↦ hx (eq_zero_of_pow_eq_zero e1)) (fun h' ↦ h' h)
  have neg (n : ℕ) (e : x^n+y^n=0) : (x/y)^n = -1 := by
    rw [div_pow,div_eq_iff (pow_ne_zero n hy)]
    linear_combination e
  have sq (n : ℕ) (e : x^n+y^n=0) : ((x/y)^2)^n = 1 := by
    rw [pow_right_comm,neg n e]; norm_num
  have h := gcd_one d (sq _ e1) (sq _ e2) (sq _ e3)
  have nd (n : ℕ) (e : x^n+y^n=0) : ¬ 2 ∣ n := by
    rintro ⟨m,rfl⟩
    have t := neg _ e
    rw [pow_mul,h,one_pow] at t
    norm_num at t
  refine ⟨by simp only [Nat.prime_two.dvd_mul, nd _ e1, nd _ e2, nd _ e3]; simp,?_⟩
  rcases sq_eq_one_iff.mp h with he|he
  · have t := neg _ e1
    rw [he,one_pow] at t
    norm_num at t
  rw [div_eq_iff hy] at he
  linear_combination he

theorem cube_sum (hx : x^3 = 1) (hy : y^3 = 1) {j : ℕ} (e : S x y j = 0) :
    (¬ 3 ∣ j) ∧ x ≠ 1 := by
  refine ⟨?_,?_⟩
  · rintro ⟨n,rfl⟩
    rw [S,pow_mul,pow_mul,hx,hy,one_pow] at e
    norm_num at e
  · intro h
    rw [S,h,one_pow] at e
    have he : y^j = -2 := by linear_combination e
    have hc : (y^j)^3 = 1 := by rw [pow_right_comm,hy,one_pow]
    rw [he] at hc
    norm_num at hc

theorem cube_pair (hx : x^3 = 1) (hy : y^3 = 1) {j : ℕ} (e : S x y j = 0) :
    y = x^2 := by
  have nx := (cube_sum hx hy e).2
  have ny := (cube_sum hy hx (j:=j) (by simpa only [S,add_right_comm] using e)).2
  have ne : x ≠ y := by
    rintro rfl
    have he : x^j = -1/2 := by unfold S at e; linear_combination e/2
    have hc : (x^j)^3 = 1 := by rw [pow_right_comm,hx,one_pow]
    rw [he] at hc
    norm_num at hc
  have quad (u : ℂ) (h : u^3 = 1) (n : u ≠ 1) : u^2+u+1 = 0 := by
    apply (mul_eq_zero.mp (show (u-1)*(u^2+u+1)=0 by linear_combination h)).resolve_left
    exact sub_ne_zero.mpr n
  have s : x+y+1 = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(x+y+1)=0 by linear_combination quad x hx nx - quad y hy ny)).resolve_left
    exact sub_ne_zero.mpr ne
  linear_combination s - quad x hx nx

theorem classify (d : CKW.Degrees a b c) (h : NoExceptions a b c)
    (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (e1 : x^a+y^a+z^a=0) (e2 : x^b+y^b+z^b=0) (e3 : x^c+y^c+z^c=0) :
    Listed a b c x y z := by
  have ap := d.ap
  have bp := ap.trans d.ab
  have cp := bp.trans d.bc
  by_cases hx : x = 0
  · simp [hx,zero_pow ap.ne',zero_pow bp.ne',zero_pow cp.ne'] at e1 e2 e3 nz
    obtain ⟨nd,t⟩ := axis d nz e1 e2 e3
    exact .inl ⟨nd,.inl ⟨hx,t⟩⟩
  by_cases hy : y = 0
  · simp [hy,zero_pow ap.ne',zero_pow bp.ne',zero_pow cp.ne'] at e1 e2 e3
    obtain ⟨nd,t⟩ := axis d (.inl hx) e1 e2 e3
    exact .inl ⟨nd,.inr (.inl ⟨hy,t⟩)⟩
  by_cases hz : z = 0
  · simp [hz,zero_pow ap.ne',zero_pow bp.ne',zero_pow cp.ne'] at e1 e2 e3
    obtain ⟨nd,t⟩ := axis d (.inl hx) e1 e2 e3
    exact .inl ⟨nd,.inr (.inr ⟨hz,t⟩)⟩
  have fix (j : ℕ) (e : x^j+y^j+z^j=0) : S (x/z) (y/z) j = 0 := by
    rw [S,div_pow,div_pow]; field_simp; linear_combination e
  have p : Point a b c (x/z) (y/z) := ⟨div_ne_zero hx hz,div_ne_zero hy hz,
    fix _ e1,fix _ e2,fix _ e3⟩
  have cx := cube_of_zero d h p
  have cy := cube_of_zero d h (x:=y/z) (y:=x/z) ⟨p.hy,p.hx,
    by simpa only [S,add_right_comm] using p.za,by simpa only [S,add_right_comm] using p.zb,
    by simpa only [S,add_right_comm] using p.zc⟩
  have ca := cube_sum cx cy p.za
  have cb := cube_sum cx cy p.zb
  have cc := cube_sum cx cy p.zc
  refine .inr ⟨by simp [Nat.prime_three.dvd_mul,ca.1,cb.1,cc.1],x/z,cx,ca.2,
    by field_simp,?_⟩
  rw [← cube_pair cx cy p.za]
  field_simp

theorem Listed.zero (l : Listed a b c x y z) {j : ℕ} (jp : 0<j)
    (jd : j ∣ a*b*c) : x^j+y^j+z^j=0 := by
  rcases l with ⟨nd,hs⟩|⟨nd,ω,hw,nw,rfl,rfl⟩
  · have oj : Odd j := Nat.odd_iff.mpr (by
      have : ¬ 2 ∣ j := fun h ↦ nd (h.trans jd)
      omega)
    have pair (u v : ℂ) (e : u+v=0) : u^j+v^j=0 := by
      rw [show u = -v by linear_combination e,oj.neg_pow]; ring
    rcases hs with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;>
      simp [zero_pow jp.ne',pair _ _ e]
  · have q : ω^2+ω+1 = 0 :=
      (mul_eq_zero.mp (show (ω-1)*(ω^2+ω+1)=0 by linear_combination hw)).resolve_left
        (sub_ne_zero.mpr nw)
    have e : ω^j = ω^(j%3) := by
      conv => lhs; rw [← Nat.mod_add_div j 3,pow_add,pow_mul,hw,one_pow,mul_one]
    have nj : ¬ 3 ∣ j := fun h ↦ nd (h.trans jd)
    rw [mul_pow,mul_pow,pow_right_comm ω 2 j,e]
    rcases show j%3 = 1 ∨ j%3 = 2 by omega with t|t
    · rw [t]; linear_combination z^j*q
    · rw [t]; linear_combination z^j*q + z^j*ω*hw
end MSW
