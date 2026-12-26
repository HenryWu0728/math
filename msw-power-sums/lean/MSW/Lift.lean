module

public import MSW.LiftPair

@[expose] public section
noncomputable section
namespace MSW.Place
open Cyclo Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [CharZero R]
variable {x y X Y : R} {m n t : ℕ}

omit [CharP k 2] [CharZero R] in
theorem Lift.ratio (rx : D.rd x=D.rd X) (hx : D.rd X ≠ 0) :
    ∃ u, D.rd u=1 ∧ x=X*u := by
  obtain ⟨u,hu⟩ := ((D.un _).mp hx).dvd (a:=x)
  refine ⟨u,?_,hu⟩
  apply mul_left_cancel₀ hx
  rw [← map_mul,← hu,rx,mul_one]

theorem lift_equal (p : Shape D x y m n t) (q : Shape D X Y m n t)
    (rx : D.rd x=D.rd X) (ry : D.rd y=D.rd Y)
    (close : D.Lo (x^m-X^m) (t+1)) : x=X ∧ y=Y := by
  have hx := nonzero q.cx
  have hy := nonzero q.cy
  obtain ⟨u,ru,ex⟩ := Lift.ratio D rx hx
  obtain ⟨v,rv,ey⟩ := Lift.ratio D ry hy
  have same (j : ℕ) (e : S x y j=0) (g : S X Y j=0) :
      X^j*(u^j-1)+Y^j*(v^j-1)=0 := by
    unfold S at e g
    rw [ex,ey,mul_pow,mul_pow] at e
    linear_combination e-g
  have em := same m p.zm q.zm
  have nx : D.rd (X^m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hx
  have ny : D.rd (Y^m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hy
  have z : u^m-1=0 := by
    by_contra nz
    obtain ⟨s,l⟩ := D.at_some nz
    have h := l.scale nx
    have r : D.Ex (v^m-1) s := by
      have e := h.neg.as_eq (show -(X^m*(u^m-1)) = Y^m*(v^m-1) by linear_combination -em)
      simpa using e.div (D.at_unit ny) rfl
    have st := h.le (close.as_eq (show x^m-X^m=X^m*(u^m-1) by rw [ex,mul_pow]; ring))
    exact Lift.separate q st ru rv l r em (same n p.zn q.zn)
  have w : v^m-1=0 := by
    rw [z,mul_zero,zero_add] at em
    exact (mul_eq_zero.mp em).resolve_left ((D.un _).mp ny).ne_zero
  rw [kill_odd D ru q.om (sub_eq_zero.mp z),mul_one] at ex
  rw [kill_odd D rv q.om (sub_eq_zero.mp w),mul_one] at ey
  exact ⟨ex,ey⟩

end MSW.Place
