module

public import MSW.ZOddTeich

@[expose] public section

/-! Signed second-digit equations for the high case of Appendix B. -/
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {x y : R} {l m : k} [CharP k 2] [PerfectRing k 2]

omit [PerfectRing k 2] [CharP k 2] in
private theorem Digit.zunique (h : D.Digit x l) (g : D.Digit x m) : l=m := by
  obtain ⟨t,e,rfl⟩ := h
  obtain ⟨s,f,rfl⟩ := g
  rw [mul_left_cancel₀ D.at_two.ne (add_left_cancel (e.symm.trans f))]

private theorem Digit.zodd_power (h : D.Digit x l) (j : ℤ) :
    ∃ u, (1+2*x)^(2*j+1)=1+2*u ∧ D.rd u=D.rd x ∧
      D.Digit u (l+((j:k)*H (D.rd x))^2) := by
  obtain ⟨t,e⟩ := D.normalized_zpow (H x) j
  let z := (1+2*x)*j*(H x+2*((j:R)-1)*(H x)^2+8*t)
  refine ⟨x+2*z,?_,?_,?_⟩
  · rw [D.zpow_odd,e]
    unfold z
    ring
  · simp [map_ofNat,CharTwo.two_eq_zero]
  have g := h.add (Digit.two D z)
  have f : D.rd z = j*H (D.rd x) := by
    have h8 : (8:k)=0 := by grind
    simp [z,H,map_ofNat,CharTwo.two_eq_zero,h8]
  simpa only [map_mul D.rd,map_ofNat,CharTwo.two_eq_zero,zero_mul,mul_zero,add_zero,f] using g

theorem Digit.zodd_eq (h : D.Digit x l) (g : D.Digit y m)
    (j : ℤ) {a b : k} (ab : a+b=1)
    (z : 1+D.lf a*(1+2*x)^(2*j+1)+D.lf b*(1+2*y)^(2*j+1) = 0) :
    OddQ (D.rd x) (D.rd y) a ∧
    highT (D.rd x) (D.rd y) l m a = ((j:k)*(a*H (D.rd x)+b*H (D.rd y)))^2 := by
  have ba : b=1+a := by grind
  refine ⟨by unfold OddQ; rw [←ba]; exact D.zodd_digit_eq ab ⟨j,rfl⟩ z,?_⟩
  obtain ⟨u,e,ru,du⟩ := h.zodd_power j
  obtain ⟨v,f,rv,dv⟩ := g.zodd_power j
  obtain ⟨r,s,ra,sb,rs⟩ := odd_roots ab
  obtain ⟨P,w,p⟩ := Digit.odd_carry_neg D rs
  rw [←ra,←sb] at w
  rw [e,f] at z
  have eq : D.lf a*u+D.lf b*v=P := by
    apply mul_left_cancel₀ D.at_two.ne
    linear_combination z-w
  have d := ((Digit.lift D a).mul du).add ((Digit.lift D b).mul dv)
  rw [eq,map_mul D.rd,map_mul D.rd,rd_lf,rd_lf,ru,rv] at d
  have t := d.zunique p
  unfold highT
  grind

private theorem Digit.zeven_power (h : D.Digit x l) (j : ℤ) :
    ∃ u, (1+2*x)^(2*j)=1+4*j*u ∧ D.rd u=H (D.rd x) ∧
      D.Digit u (l+D.rd x^3+(((j:k)-1)*H (D.rd x)^2)^2) := by
  obtain ⟨t,e⟩ := D.normalized_zpow (H x) j
  let z := ((j:R)-1)*H x^2+4*t
  have a : D.rd (H x) = H (D.rd x) := by simp [H]
  refine ⟨H x + 2*z,?_,?_,?_⟩
  · rw [zpow_twice,show (1+2*x)^2=1+4*H x by unfold H; ring,e]
    unfold z
    ring
  · simp [map_ofNat,CharTwo.two_eq_zero,a]
  have f : D.rd z=((j:k)-1)*H (D.rd x)^2 := by
    have h4 : (4:k)=0 := by grind
    simp [z,map_ofNat,h4,a]
  have g := h.evalH.add (Digit.two D z)
  simpa only [map_mul D.rd,map_ofNat,CharTwo.two_eq_zero,zero_mul,mul_zero,add_zero,f] using g

theorem Digit.zeven_eq [CharZero R] (h : D.Digit x l) (g : D.Digit y m)
    (j : ℤ) (jp : j ≠ 0) {a b : k} (ab : a+b=1) (cy : 1+a*b=0)
    (z : 1+D.lf a*(1+2*x)^(2*j)+D.lf b*(1+2*y)^(2*j) = 0) :
    a*H (D.rd x)+b*H (D.rd y)=0 ∧
    highT (D.rd x) (D.rd y) l m a = b*D.rd x^3+a*D.rd y^3+H (D.rd x)*H (D.rd y)+
      (((j:k)-1)*(a*H (D.rd x)^2+b*H (D.rd y)^2))^2+D.rd x*D.rd y := by
  obtain ⟨u,e,ru,du⟩ := h.zeven_power j
  obtain ⟨v,f,rv,dv⟩ := g.zeven_power j
  have C := (D.odd_cube ab cy).2.2
  rw [e,f] at z
  have eq : D.lf a*u+D.lf b*v=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:R) ≠ 0) (Int.cast_ne_zero.mpr jp))
    linear_combination z-C
  constructor
  · simpa only [map_add,map_mul,rd_lf,ru,rv,map_zero] using congrArg D.rd eq
  have d := ((Digit.lift D a).mul du).add ((Digit.lift D b).mul dv)
  rw [eq,map_mul D.rd,map_mul D.rd,rd_lf,rd_lf,ru,rv] at d
  have t := d.zero
  unfold highT
  grind

end MSW.Place
