module

public import MSW.BelowCycloCases
public import MSW.Lift
public import MSW.Point

@[expose] public section

/-! Pullback from equal powers, and the leading coefficient under a cyclic
permutation of projective coordinates. -/
noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y X Y T U A B : R} {m n d t j l : ℕ}

theorem pullback [PerfectRing k 2] (od : Odd d) (rx : D.rd x=D.rd X)
    (ry : D.rd y=D.rd Y) (nx : D.rd X ≠ 0) (ny : D.rd Y ≠ 0)
    (z : S x y d=0) (Z : S X Y d=0) (np : 0<n)
    (e : x^n=X^n) (g : y^n=Y^n) : x=X ∧ y=Y := by
  obtain ⟨u,ru,ex⟩ := Lift.ratio D rx nx
  obtain ⟨v,rv,ey⟩ := Lift.ratio D ry ny
  rw [ex,mul_pow] at e
  rw [ey,mul_pow] at g
  have un : u^n=1 := mul_left_cancel₀ (pow_ne_zero n ((D.un _).mp nx).ne_zero)
    (by rw [e,mul_one])
  have vn : v^n=1 := mul_left_cancel₀ (pow_ne_zero n ((D.un _).mp ny).ne_zero)
    (by rw [g,mul_one])
  obtain ⟨a,ra,ua⟩ := Below.linear D (by simp [ru] : D.rd (u-1)=0) od
  obtain ⟨b,rb,vb⟩ := Below.linear D (by simp [rv] : D.rd (v-1)=0) od
  rw [add_sub_cancel] at ua vb
  unfold S at z Z
  rw [ex,ey,mul_pow,mul_pow,ua,vb] at z
  have dn : D.rd (Y^d*b)≠0 := by rw [map_mul,map_pow,rb,mul_one];exact pow_ne_zero _ ny
  obtain ⟨r,er⟩ : u-1 ∣ v-1 := by
    apply ((D.un _).mp dn).dvd_mul_left.mp
    exact ⟨-(X^d*a),by linear_combination z-Z⟩
  have hu : u-1=0 := by
    by_contra ne
    have eq : X^d*a+Y^d*b*r=0 := by
      apply mul_left_cancel₀ ne
      rw [er] at z
      linear_combination z-Z
    have h := congrArg D.rd eq
    rw [map_add,map_mul,map_mul,map_mul,map_pow,map_pow,ra,rb,mul_one,mul_one,map_zero] at h
    have r₀ : D.rd r ≠ 0 := by
      intro t
      rw [t,mul_zero,add_zero] at h
      exact pow_ne_zero d nx h
    have r₁ : D.rd r ≠ 1 := by
      intro t
      rw [t,mul_one] at h
      apply one_ne_zero (α:=k)
      linear_combination Below.reduce D Z-h
    exact ne (Below.kill D (by simp [ru] : D.rd (u-1)=0) r₀ r₁ np
      (by rw [add_sub_cancel,un]) (by rw [←er,add_sub_cancel,vn]))
  rw [hu,zero_mul] at er
  rw [sub_eq_zero.mp hu,mul_one] at ex
  rw [sub_eq_zero.mp er,mul_one] at ey
  exact ⟨ex,ey⟩

omit [CharP k 2] in
theorem cube_close (ab : Pair D A B) (et : D.Ex T t) (eu : D.Ex U t)
    (l₁ : D.Lo (T^3-2^l) (3*t+1)) (l₂ : D.Lo (U^3-2^l) (3*t+1)) :
    D.Lo (T-U) (t+1) ∨ D.Lo (T-A*U) (t+1) ∨ D.Lo (T-B*U) (t+1) := by
  have p : D.Lo ((T-U)*(T-A*U)*(T-B*U)) (3*t+1) := by
    apply (l₁.sub l₂).as_eq
    linear_combination (T-U)*U*T*ab.sum - (T-U)*U^2*ab.prod
  by_contra! no
  obtain ⟨a,b,c⟩ := no
  have l := D.exact_of (et.lo.sub eu.lo) a
  have m := D.exact_of (et.lo.sub (eu.lo.left A)) b
  have n := D.exact_of (et.lo.sub (eu.lo.left B)) c
  have := ((l.mul m).mul n).le p
  omega

omit [CharP k 2] in
theorem rotate (ab : Pair D A B) (et : D.Ex T t) (eu : D.Ex U t)
    (tp : 0<t) (e : (A+T)*(A+U)=B-T) :
    D.Lo (U-A*T) (t+1) := by
  apply (D.at_unit ab.na).cancel
  exact ((et.lo.mul eu.lo).neg.down (by omega : 0+(t+1)≤_)).as_eq
    (by linear_combination -e + (1+T)*ab.sq + T*ab.sum)

theorem rotate_close (p : Aligned D x y m n t l) (q : Aligned D X Y m n t l)
    (rx : D.rd x=D.rd X) (e : x*X=y) :
    D.Lo ((X^m-D.lf (D.rd x^m))-D.lf (D.rd x^m)*(x^m-D.lf (D.rd x^m))) (t+1) := by
  have ab := cyclo_pair D p.shape.cx p.shape.cy p.shape.zm
  rw [←map_pow D.lf,←map_pow D.lf] at ab
  have et := q.shape.et
  rw [←rx] at et
  apply rotate ab p.shape.et et p.shape.tp
  rw [add_sub_cancel,add_sub_cancel,←mul_pow,e]
  have z := p.shape.zm
  unfold S at z
  linear_combination z-ab.sum

end MSW.Place.Cyclo
