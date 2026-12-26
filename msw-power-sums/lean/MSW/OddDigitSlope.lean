module

public import MSW.DoubleMixed
public import MSW.OddSlope

@[expose] public section
noncomputable section
namespace MSW.Place.Window
open Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T Z : R} {m e h i t : ℕ} {A B : k}

omit [CharP k 2] [PerfectRing k 2] in
/-- Extracting the first two coefficients via a divided difference. -/
theorem two_terms (et : D.Ex T t) (ht : 0<t) (_te : 2*t≤D.e)
    {u v a b w : k}
    (eq : D.Lo (Z*(D.lf u+D.lf a*T)-D.lf w*(D.lf v+D.lf b*T)) (2*t))
    (_s : D.Lo (delta D Z) t) {z : R} (hz : delta D Z=T*z) :
    D.rd Z*u=w*v ∧ D.rd z*u+D.rd Z*a=w*b := by
  have e := eq.red (by omega)
  simp only [map_sub,map_add,map_mul,rd_lf,et.lo.red ht,mul_zero,add_zero,sub_eq_zero] at e
  have eq' : D.Lo (T*(z*D.lf u+Z*D.lf a-D.lf w*D.lf b)) (2*t) := by
    have e' := congrArg D.lf e
    rw [map_mul,map_mul] at e'
    unfold delta at hz
    exact eq.as_eq (by linear_combination D.lf u*hz + e')
  rw [two_mul] at eq'
  have r := (et.cancel eq').red ht
  exact ⟨e, by simpa [sub_eq_zero] using r⟩

structure Digit (A B : k) (T Z : R) (t h : ℕ) : Prop where
  depth : t*h=D.e
  size : D.Ex T t
  pos : 0<t
  order : ∃ i, h=2^i*2
  neq : 1+A*B ≠ 0
  exact : D.Ex (delta D Z) t
  eq : D.Lo (Z*(D.lf ((A^h)^2+A)+T) - D.lf ((A*B)^h)*(D.lf (A^h+A)+T)) (2*t)

omit [PerfectRing k 2] in
theorem alt (s : A+B=1) (a : A≠0) (b : B≠0) (cy : 1+A*B=0) (i : ℕ) :
    A^(2^i)=A ∨ A^(2^i)=B := by
  have aa : A^2=B := by grind
  have bb : B^2=A := by grind
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_mul]
    rcases ih with e|e <;> simp [e,aa,bb]

omit [PerfectRing k 2] in
theorem make_digit (a : A≠0) (b : B≠0) (s : A+B=1)
    (et : D.Ex T t) (ht : 0<t) (th : t*h=D.e) (hi : h=2^i*2)
    (hz : T^h=2*Z)
    (eq : D.Lo (Z*(D.lf ((A^h)^2+A)+T) - D.lf ((A*B)^h)*(D.lf (A^h+A)+T)) (2*t)) :
    Digit D A B T Z t h := by
  have nh := distinct a b s hi
  have te : 2*t≤D.e := by
    rw [← th,mul_comm]
    exact Nat.mul_le_mul_left _ (by rw [hi]; have : 0<2^i := (by positivity); omega)
  have zu : D.rd Z ≠ 0 := by
    have ez := (et.pow h).div D.at_two hz
    rw [th,Nat.sub_self] at ez
    obtain ⟨w,hw,ew⟩ := ez
    simpa [ew]
  have zz := eq.red (by omega)
  simp only [map_sub,map_mul,map_add,rd_lf,et.lo.red ht,add_zero,sub_eq_zero] at zz
  have nd := pow_ne_zero h (mul_ne_zero a b)
  have n₁ : (A^h)^2+A≠0 := by
    intro z
    rw [z,mul_zero] at zz
    exact nh (((mul_eq_zero.mp zz.symm).resolve_left nd).trans z.symm)
  have n₂ : A^h+A≠0 := by
    intro z
    rw [z,mul_zero] at zz
    exact n₁ ((mul_eq_zero.mp zz).resolve_left zu)
  have lo : D.Lo (delta D Z) t := by
    apply Double.coeff D n₁ ht (by omega)
    refine ⟨(A*B)^h*(A^h+A),?_⟩
    rw [map_mul D.lf]
    exact ((eq.down (show t≤2*t by omega)).sub (et.lo.left (Z-D.lf ((A*B)^h)))).as_eq (by ring)
  obtain ⟨z,hz'⟩ := et.dvd lo
  have g := two_terms D et ht te (a:=1) (b:=1) (u:=(A^h)^2+A) (v:=A^h+A) (w:=(A*B)^h)
    (by simpa only [map_one,one_mul] using eq) lo hz'
  have nz : D.rd z≠0 := by
    intro e
    have h' := g.2
    rw [e,zero_mul,zero_add,mul_one,mul_one] at h'
    rw [← h'] at zz
    exact nh (mul_left_cancel₀ zu zz.symm)
  refine ⟨th,et,ht,⟨i,hi⟩,?_,hz'.symm ▸ et.scale_right nz,eq⟩
  intro cy
  have aa : B^2=A := by grind
  rcases alt s a b cy (i+1) with ha|ha
  · rw [pow_succ,←hi] at ha; exact n₂ (by rw [ha,CharTwo.add_self_eq_zero])
  · rw [pow_succ,←hi] at ha; exact n₁ (by rw [ha,aa,CharTwo.add_self_eq_zero])

variable [CharZero R]
theorem digit (hm : Odd m) (he : Odd e) (me : m < e) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (ze : S x y e=0) (et : D.Ex (x-D.lf (D.rd x)) t)
    (ey : D.Ex (y-D.lf (D.rd y)) t) (ht : 0<t) (th : t*h=D.e) (ev : Even h)
    (hz : (x^m-D.lf (D.rd x^m))^h=2*Z) :
    Digit D (D.rd x^m) (D.rd y^m) (x^m-D.lf (D.rd x^m)) Z t h := by
  have hh : 2≤h := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (th.symm ▸ D.ep : 0<t*h))
    (even_iff_two_dvd.mp ev)
  obtain ⟨i,hi⟩ := dyadic D hm he me hx hy zm ze et ey ht th hh (.inl ev)
  exact make_digit D (pow_ne_zero _ hx) (pow_ne_zero _ hy) (D.odd_sum zm) (D.odd_ex hm hx et)
    ht th hi hz (dyadic_eq D hm he me hx hy zm ze et ey ht th rfl hi rfl hz)

end MSW.Place.Window
