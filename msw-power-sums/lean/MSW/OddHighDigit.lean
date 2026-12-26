module

public import MSW.OddTeich
public import MSW.OddDigits

@[expose] public section

/-!
Binary arithmetic in the Teichmüller subring. The second digit is
recorded after squaring to make both carry rules polynomial.
-/
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] (D : Place R k)

def Digit (x : R) (d : k) : Prop :=
  ∃ t, x=D.lf (D.rd x)+2*t ∧ D.rd t^2=d

variable {D} {x y : R} {l m : k}

theorem Digit.lift (D : Place R k) (a : k) : D.Digit (D.lf a) 0 :=
  ⟨0,by simp,by simp⟩

theorem Digit.one (D : Place R k) : D.Digit 1 0 := by simpa using Digit.lift D 1

theorem Digit.zero (h : D.Digit 0 l) : l=0 := by
  obtain ⟨t,e,rfl⟩ := h
  rw [map_zero,map_zero,zero_add] at e
  rw [(mul_eq_zero.mp e.symm).resolve_left D.at_two.ne]
  simp

theorem Digit.mul (h : D.Digit x l) (g : D.Digit y m)
    [CharP k 2] : D.Digit (x*y) (D.rd x^2*m+D.rd y^2*l) := by
  obtain ⟨u,e,rfl⟩ := h
  obtain ⟨v,f,rfl⟩ := g
  refine ⟨D.lf (D.rd x)*v+u*y,?_,?_⟩
  · rw [map_mul,map_mul]
    linear_combination y*e+D.lf (D.rd x)*f
  · rw [map_add,map_mul,map_mul,rd_lf,add_pow_expChar,mul_pow,mul_pow,mul_comm (D.rd u ^ 2)]

variable [CharP k 2]

theorem Digit.two (D : Place R k) (x : R) : D.Digit (2*x) (D.rd x^2) :=
  ⟨x,by rw [map_mul,map_ofNat,show (2:k)=0 from CharTwo.two_eq_zero,zero_mul,map_zero,zero_add],rfl⟩

theorem Digit.neg (h : D.Digit x l) : D.Digit (-x) (l+D.rd x^2) := by
  obtain ⟨t,e,rfl⟩ := h
  refine ⟨-t-D.lf (D.rd x),?_,?_⟩
  · rw [map_neg,CharTwo.neg_eq (D.rd x)]
    linear_combination -e
  · rw [map_sub,map_neg,rd_lf]
    grind

variable [PerfectRing k 2]

theorem Unram.digit (h : D.Unram x) : ∃ d, D.Digit x d := by
  obtain ⟨t,e⟩ := h.two
  exact ⟨_,t,by linear_combination e,rfl⟩

private theorem teich_carry (D : Place R k) (a b : k) :
    ∃ c, D.lf a + D.lf b = D.lf (a+b)+2*c ∧ D.rd c^2=a*b := by
  obtain ⟨u,rfl⟩ := (frobeniusEquiv k 2).surjective a
  obtain ⟨v,rfl⟩ := (frobeniusEquiv k 2).surjective b
  change ∃ c, D.lf (u^2)+D.lf (v^2)=D.lf (u^2+v^2)+2*c ∧ D.rd c^2=u^2*v^2
  obtain ⟨t,e⟩ := D.at_two.dvd (D.same.mp (show
    D.tr D.e (D.lf u+D.lf v)=D.tr D.e (D.lf (u+v)) by rw [map_add,D.lift_add]))
  refine ⟨2*t*(D.lf (u+v)+t)-D.lf u*D.lf v,?_,?_⟩
  · rw [←add_pow_expChar,map_pow,map_pow,map_pow]
    linear_combination (D.lf u+D.lf v+D.lf (u+v)+2*t)*e
  · simp only [map_sub,map_mul,map_ofNat,rd_lf,CharTwo.two_eq_zero,zero_mul,zero_sub,even_two.neg_pow,mul_pow]

theorem Digit.add (h : D.Digit x l) (g : D.Digit y m) :
    D.Digit (x+y) (l+m+D.rd x*D.rd y) := by
  obtain ⟨t,e,rfl⟩ := h
  obtain ⟨s,f,rfl⟩ := g
  obtain ⟨c,a,b⟩ := teich_carry D (D.rd x) (D.rd y)
  refine ⟨t+s+c,?_,?_⟩
  · rw [map_add]
    linear_combination e+f+a
  · rw [map_add,map_add,add_pow_expChar,add_pow_expChar,b]

theorem Digit.evalH (h : D.Digit x l) : D.Digit (H x) (l+D.rd x^3) := by
  have a := h.add (h.mul h)
  rw [map_mul,CharTwo.add_self_eq_zero,add_zero,show D.rd x*(D.rd x*D.rd x)=D.rd x^3 by ring] at a
  simpa only [MSW.Place.H,pow_two] using a

theorem Digit.odd_carry_neg (D : Place R k) {a b : k} (ab : a+b=1) :
    ∃ P, 1+D.lf (a^2)+D.lf (b^2) = -2*P ∧ D.Digit P ((1+a*b)^2) := by
  obtain ⟨t,e,d⟩ := D.odd_carry ab
  let v := t^2-t
  refine ⟨D.lf (a*b)+ -1+2*(-v),?_,?_⟩
  · rw [map_pow,map_pow,map_mul]
    unfold v
    linear_combination (D.lf a + D.lf b - 1 + 2*t)*e
  have r := ((Digit.lift D (a*b)).add (Digit.one D).neg).add (Digit.two D (-v))
  have z : D.rd (-v)^2=(1+a*b)^2+(1+a*b) := by
    unfold v
    rw [map_neg,map_sub,map_pow]
    grind
  rw [z,map_add,map_neg,map_one,rd_lf,map_mul D.rd,map_ofNat,show (2:k)=0 from CharTwo.two_eq_zero,zero_mul,mul_zero,
    add_zero] at r
  convert r using 1
  grind


omit [PerfectRing k 2] [CharP k 2] in
private theorem Digit.unique (h : D.Digit x l) (g : D.Digit x m) : l=m := by
  obtain ⟨t,e,rfl⟩ := h
  obtain ⟨s,f,rfl⟩ := g
  rw [mul_left_cancel₀ D.at_two.ne (add_left_cancel (e.symm.trans f))]

private theorem Digit.odd_power (h : D.Digit x l) (j : ℕ) :
    ∃ u, (1+2*x)^(2*j+1)=1+2*u ∧ D.rd u=D.rd x ∧
      D.Digit u (l+((j:k)*H (D.rd x))^2) := by
  obtain ⟨t,e⟩ := D.normalized_pow (H x) j
  let z := (1+2*x)*j*(H x+2*((j:R)-1)*(H x)^2+8*t)
  refine ⟨x+2*z,?_,?_,?_⟩
  · rw [pow_succ,pow_mul,show (1+2*x)^2=1+4*H x by unfold H; ring,e]
    unfold z
    ring
  · simp [map_ofNat,CharTwo.two_eq_zero]
  have g := h.add (Digit.two D z)
  have f : D.rd z = j*H (D.rd x) := by
    have h8 : (8:k)=0 := by grind
    simp [z,H,map_ofNat,CharTwo.two_eq_zero,h8]
  simpa only [map_mul D.rd,map_ofNat,CharTwo.two_eq_zero,zero_mul,mul_zero,add_zero,f] using g

def highT (x y l m a : k) :=
  a^2*l + (1+a)^2*m + a*(1+a)*x*y + 1 + a*(1+a)

theorem Digit.odd_eq (h : D.Digit x l) (g : D.Digit y m)
    (j : ℕ) {a b : k} (ab : a+b=1)
    (z : 1+D.lf a*(1+2*x)^(2*j+1)+D.lf b*(1+2*y)^(2*j+1) = 0) :
    OddQ (D.rd x) (D.rd y) a ∧
    highT (D.rd x) (D.rd y) l m a = ((j:k)*(a*H (D.rd x)+b*H (D.rd y)))^2 := by
  have ba : b=1+a := by grind
  refine ⟨by unfold OddQ; rw [←ba]; exact D.odd_digit_eq ab ⟨j,rfl⟩ z,?_⟩
  obtain ⟨u,e,ru,du⟩ := h.odd_power j
  obtain ⟨v,f,rv,dv⟩ := g.odd_power j
  obtain ⟨r,s,ra,sb,rs⟩ := odd_roots ab
  obtain ⟨P,w,p⟩ := Digit.odd_carry_neg D rs
  rw [←ra,←sb] at w
  rw [e,f] at z
  have eq : D.lf a*u+D.lf b*v=P := by
    apply mul_left_cancel₀ D.at_two.ne
    linear_combination z-w
  have d := ((Digit.lift D a).mul du).add ((Digit.lift D b).mul dv)
  rw [eq,map_mul D.rd,map_mul D.rd,rd_lf,rd_lf,ru,rv] at d
  have t := d.unique p
  unfold highT
  grind

private theorem Digit.even_power (h : D.Digit x l) (j : ℕ) :
    ∃ u, (1+2*x)^(2*j)=1+4*j*u ∧ D.rd u=H (D.rd x) ∧
      D.Digit u (l+D.rd x^3+(((j:k)-1)*H (D.rd x)^2)^2) := by
  obtain ⟨t,e⟩ := D.normalized_pow (H x) j
  let z := ((j:R)-1)*H x^2+4*t
  have a : D.rd (H x) = H (D.rd x) := by simp [H]
  refine ⟨H x + 2*z,?_,?_,?_⟩
  · rw [pow_mul,show (1+2*x)^2=1+4*H x by unfold H; ring,e]
    unfold z
    ring
  · simp [map_ofNat,CharTwo.two_eq_zero,a]
  have f : D.rd z=((j:k)-1)*H (D.rd x)^2 := by
    have h4 : (4:k)=0 := by grind
    simp [z,map_ofNat,h4,a]
  have g := h.evalH.add (Digit.two D z)
  simpa only [map_mul D.rd,map_ofNat,CharTwo.two_eq_zero,zero_mul,mul_zero,add_zero,f] using g

theorem Digit.even_eq [CharZero R] (h : D.Digit x l) (g : D.Digit y m)
    (j : ℕ) (jp : j ≠ 0) {a b : k} (ab : a+b=1) (cy : 1+a*b=0)
    (z : 1+D.lf a*(1+2*x)^(2*j)+D.lf b*(1+2*y)^(2*j) = 0) :
    a*H (D.rd x)+b*H (D.rd y)=0 ∧
    highT (D.rd x) (D.rd y) l m a = b*D.rd x^3+a*D.rd y^3+H (D.rd x)*H (D.rd y)+
      (((j:k)-1)*(a*H (D.rd x)^2+b*H (D.rd y)^2))^2+D.rd x*D.rd y := by
  obtain ⟨u,e,ru,du⟩ := h.even_power j
  obtain ⟨v,f,rv,dv⟩ := g.even_power j
  have C := (D.odd_cube ab cy).2.2
  rw [e,f] at z
  have eq : D.lf a*u+D.lf b*v=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:R) ≠ 0) (Nat.cast_ne_zero.mpr jp))
    linear_combination z-C
  constructor
  · simpa only [map_add,map_mul,rd_lf,ru,rv,map_zero] using congrArg D.rd eq
  have d := ((Digit.lift D a).mul du).add ((Digit.lift D b).mul dv)
  rw [eq,map_mul D.rd,map_mul D.rd,rd_lf,rd_lf,ru,rv] at d
  have t := d.zero
  unfold highT
  grind

end MSW.Place
