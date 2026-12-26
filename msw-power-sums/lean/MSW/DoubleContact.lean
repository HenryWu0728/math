module

public import MSW.DoubleDigits

@[expose] public section
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {m d i t : ℕ}
namespace Double

/-- The even equation fixes the ramification index and determines the first
nonconstant digit of T^H/2 in the tangent case. -/
structure Contact (x y : R) (m d i t h : ℕ) (Z : R) : Prop where
  pos : 0<h
  depth : t*(2^(i+1)*h)=D.e
  eq : (x^m-D.lf (D.rd x^m))^(2^(i+1)*h)=2*Z
  low : D.Lo (Z-D.lf (D.rd Z)) (t*2^i)
  exact : 1<h → D.Ex (Z-D.lf (D.rd Z)) (t*2^i)
  agree : 1<h → D.rd x^d = D.rd x^m ∧ D.rd y^d = D.rd y^m
  shape : ∃ s : ℕ, h=2^s ∨ (h=2^s+1 ∧ (D.rd x^m)^(2^s)=D.rd x^m)
  small : i=0 → 1<h → Even h →
    D.Lo (Z * D.lf ((D.rd x^m)^(2^(i+1)*h)+(D.rd x^m)^2) -
      D.lf ((D.rd x^m*D.rd y^m)^(2^(i+1)*h)) *
        (D.lf (1+D.rd x^m*D.rd y^m)+(x^m-D.lf (D.rd x^m)))) (2*t)

omit [PerfectRing k 2] in
lemma distinct {x y : R} (zm : S x y m=0) (zn : S x y (2^(i+1)*d) = 0)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d) ≠ 0) : d ≠ m := by
  rintro rfl
  obtain ⟨W,hW,tw⟩ := evenSquare D zn _ (congrArg (D.tr D.e) zm.symm)
  rw [zero_pow (by positivity),eq_comm] at hW
  have hw := (mul_eq_zero.mp hW).resolve_left D.at_two.ne
  have hv := D.same.mp (tw.trans (map_pow (D.tr D.e) _ _).symm)
  have hh := hv.red D.ep
  rw [hw,map_sub,map_zero,zero_sub,neg_eq_zero,map_pow,E,map_add,map_mul,map_add,
    map_pow,map_pow,evenResidue D zn] at hh
  apply nc
  rw [Nat.mul_comm,pow_mul,pow_mul,← mul_pow]
  have hz' : 1+D.rd x^d*D.rd y^d=0 := eq_zero_of_pow_eq_zero hh
  rw [show D.rd x^d*D.rd y^d=1 by grind,one_pow,CharTwo.add_self_eq_zero]

lemma contact (hm : Odd m) (hd : Odd d) (x y : R)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : S x y m = 0)
    (zn : S x y (2^(i+1)*d) = 0) (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0)
    (ht : 0<t) (et : D.Ex (x - D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t) :
    ∃ h Z, Contact D x y m d i t h Z := by
  have hd₁ := localData D hm hx hy et ey zm (evenResidue D zn)
  obtain ⟨h,c,hp,hc,hz,hg,hs⟩ := hd₁.shape hm hd (distinct D zm zn nc)
  have e := D.odd_ex hm hx et
  obtain ⟨he,Z,eq,hz'⟩ := liftShape D zn nc ht e hc (h:=h) (by
    unfold S;rw [map_add,map_add,map_one];exact hz)
  have he' : t*2^(i+1) ≤ D.e := by
    rw [← he,← mul_assoc]
    exact Nat.le_mul_of_pos_right _ hp
  have he₂ : t*2^i ≤ D.e := (Nat.mul_le_mul_left t (Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.le_succ i))).trans he'
  have more (hh : 1<h) : D.Lo (Z*D.lf (c^(2^(i+1))) -
      (D.lf ((1+D.rd x^m*D.rd y^m)^(2^i)) + (x^m-D.lf (D.rd x^m))^(2^i))) (t*2^(i+1)) := by
    obtain ⟨ha,hb,_⟩ := hg hh
    rw [ha,hb] at hd₁
    apply nextDigit D e he' hz'
    unfold E
    rw [map_add,map_add,map_mul]
    exact hd₁.tangent hd
  refine ⟨h,Z,hp,he,eq,baseDigit D e ht he₂ et.lo ey.lo (pow_ne_zero _ hc) hz',
    fun hh => exactDigit D e ht (pow_ne_zero _ hc) (more hh),
    fun hh => ⟨(hg hh).1,(hg hh).2.1⟩,hs,?_⟩
  rintro rfl hh hev
  have hh' := more hh
  simp only [pow_zero,pow_one,pow_succ 2 0, one_mul] at hh'
  have hco := (hg hh).2.2 hev
  let a := D.rd x^m
  let b := D.rd y^m
  have ec : a^(2*h)+a^2 = c^2*(a*b)^(2*h) := by
    rw [Nat.mul_comm 2 h,pow_mul,pow_mul (a*b),← mul_pow,hco]
    rw [add_sq,CharTwo.two_eq_zero (R:=k),zero_mul,zero_mul,add_zero]
  change D.Lo (Z*D.lf (a^(2*h)+a^2) - D.lf ((a*b)^(2*h))*_) _
  rw [ec,map_mul, Nat.mul_comm 2 t]
  convert hh'.left (D.lf ((a*b)^(2*h))) using 1
  ring

end Double

theorem even_contact (hm : Odd m) (hd : Odd d) (ip : 0 < i) (x y : R)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : S x y m = 0)
    (zn : S x y (2^i*d) = 0) (nc : 1+D.rd x^(2^i*d)*D.rd y^(2^i*d)≠0)
    (ht : 0<t) (et : D.Ex (x - D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t) :
    ∃ h : ℕ, 0<h ∧ t*(2^i*h)=D.e ∧
      (4≤2^i → ∃ Z, (x-D.lf (D.rd x))^(2^i*h)=2*Z ∧ D.Lo (Z-D.lf (D.rd Z)) (2*t)) ∧
      (1<h → D.rd x^d = D.rd x^m) ∧
      (i=1 → 1<h → Even h → ∃ Z, (x^m-D.lf (D.rd x^m))^(2^i*h) = 2*Z ∧
        D.Lo (Z * D.lf ((D.rd x^m)^(2^i*h)+(D.rd x^m)^2) -
          D.lf ((D.rd x^m*D.rd y^m)^(2^i*h))*(D.lf (1+D.rd x^m*D.rd y^m)+
            (x^m-D.lf (D.rd x^m)))) (2*t)) ∧
      (∃ s : ℕ, h=2^s ∨ (h=2^s+1 ∧ (D.rd x^m)^(2^s)=D.rd x^m)) := by
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨h,Z,H⟩ := Double.contact D hm hd x y hx hy zm zn nc ht et ey
    refine ⟨h,H.pos,H.depth,?_,fun hh => (H.agree hh).1,?_,H.shape⟩
    · intro he
      obtain ⟨W,hw,hl⟩ := Double.baseTransfer D hm hx ht et H.pos H.depth H.eq H.low
      rw [pow_succ] at he
      exact ⟨W,hw,hl.down (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))⟩
    · exact fun he hh hv => ⟨Z,H.eq,H.small (by omega) hh hv⟩

end MSW.Place
