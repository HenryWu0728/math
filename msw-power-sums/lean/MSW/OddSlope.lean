module

public import MSW.Slope
public import MSW.DoubleDigits

@[expose] public section
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {x y T Z : R} {m e h i t : ℕ}

omit [PerfectRing k 2] [CharZero R] in
theorem Window.distinct {A B : k} (hA : A≠0) (hB : B≠0) (s : A+B=1)
    (hq : h=2^i*2) : A^h+A ≠ (A^h)^2+A := by
  intro eq
  have hu := pow_ne_zero h hA
  have he := add_right_cancel eq
  rw [pow_two] at he
  have one := mul_left_cancel₀ hu (he.symm.trans (mul_one _).symm)
  rw [hq,← pow_succ,← one_pow (M:=k) (2^(i+1)),← sub_eq_zero,← sub_pow_expChar_pow] at one
  have a := sub_eq_zero.mp (eq_zero_of_pow_eq_zero one)
  rw [a] at s
  exact hB (by linear_combination s)

theorem odd_slope (hm : Odd m) (he : Odd e) (me : m < e) (x y : R)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : S x y m=0) (ze : S x y e=0)
    (hh : 2 ≤ h) (ht : 0 < t) (ht' : t*h = D.e) (et : D.Ex (x - D.lf (D.rd x)) t)
    (ey : D.Ex (y-D.lf (D.rd y)) t)
    (shape : ∃ s : ℕ, h=2^s ∨ (h=2^s+1 ∧ (D.rd x^m)^(2^s)=D.rd x^m)) :
    ∃ Z : R, (x-D.lf (D.rd x))^h = 2*Z ∧ D.Lo (Z - D.lf (D.rd Z)) t := by
  obtain ⟨i,hi⟩ := Window.dyadic D hm he me hx hy zm ze et ey ht ht' hh (.inr shape)
  let A := D.rd x^m
  let B := D.rd y^m
  let T := x^m-D.lf A
  have ex : D.Ex T t := D.odd_ex hm hx et
  obtain ⟨Z,hz⟩ := D.at_two.dvd ((ex.pow h).lo.down ht'.ge)
  have ed := Window.dyadic_eq D hm he me hx hy zm ze et ey ht ht' (i:=i) rfl hi rfl hz
  have te : t ≤ D.e := by rw [← ht']; exact Nat.le_mul_of_pos_right _ (by omega)
  have hd : D.Lo (Z*D.lf ((A^h)^2+A)-D.lf ((A*B)^h*(A^h+A))) t := by
    rw [map_mul D.lf ((A*B)^h)]
    exact ((ed.down (show t≤2*t by omega)).sub (ex.lo.left (Z-D.lf ((A*B)^h)))).as_eq
      (by unfold T A B; ring)
  have a : A≠0 := pow_ne_zero _ hx
  have b : B≠0 := pow_ne_zero _ hy
  have ne : (A^h)^2+A ≠ 0 := by
    intro z
    have e := hd.red ht
    rw [map_sub,map_mul,D.rd_lf,D.rd_lf,z,mul_zero,zero_sub,neg_eq_zero] at e
    have g := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (mul_ne_zero a b))
    exact Window.distinct a b (D.odd_sum zm) hi (g.trans z.symm)
  have lo := Double.coeff D ne ht te ⟨_,hd⟩
  have heq : h=2^(0+1)*2^i := by rw [hi]; norm_num; ring
  rw [heq] at ht' hz ⊢
  simpa only [pow_zero,mul_one] using Double.baseTransfer D hm hx ht et
    (pow_pos (by decide) i) ht' hz (by simpa using lo)

end MSW.Place
