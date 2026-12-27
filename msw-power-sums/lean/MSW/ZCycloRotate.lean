module

public import MSW.ZCycloShape

/-!
Pull equality of powers back to the original points using an odd equation.
Track the leading term under the cyclic permutation `(x,y) ↦ (y/x,1/x)`.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y X Y T U A B : R} {m d : ℤ} {n t j l : ℕ}

theorem pullback [PerfectRing k 2] (od : Odd d) (rx : D.rd x=D.rd X)
    (ry : D.rd y=D.rd Y) (nx : D.rd X ≠ 0) (ny : D.rd Y ≠ 0)
    (z : ZS x y d=0) (Z : ZS X Y d=0) (np : 0<n)
    (e : x^n=X^n) (g : y^n=Y^n) : x=X ∧ y=Y := by
  obtain ⟨u,ru,ex⟩ := Lift.ratio D rx nx
  obtain ⟨v,rv,ey⟩ := Lift.ratio D ry ny
  rw [ex,mul_pow] at e
  rw [ey,mul_pow] at g
  have un : u^n=1 := mul_left_cancel₀ (pow_ne_zero n ((D.un _).mp nx).ne_zero)
    (by rw [e,mul_one])
  have vn : v^n=1 := mul_left_cancel₀ (pow_ne_zero n ((D.un _).mp ny).ne_zero)
    (by rw [g,mul_one])
  obtain ⟨a,ua,ra⟩ := rd_linear ru od
  obtain ⟨b,vb,rb⟩ := rd_linear rv od
  unfold ZS at z Z
  rw [ex,ey,zp_mul,zp_mul,ua,vb] at z
  have dn : D.rd (Y^d*b)≠0 := by rw [map_mul,D.rd_zp,rb,mul_one];exact zpow_ne_zero _ ny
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
    rw [map_add,map_mul,map_mul,map_mul,D.rd_zp,D.rd_zp,ra,rb,mul_one,mul_one,map_zero] at h
    have r₀ : D.rd r ≠ 0 := by
      intro t
      rw [t,mul_zero,add_zero] at h
      exact zpow_ne_zero d nx h
    have r₁ : D.rd r ≠ 1 := by
      intro t
      rw [t,mul_one] at h
      apply one_ne_zero (α:=k)
      linear_combination reduction D Z-h
    exact ne (Below.kill D (by simp [ru] : D.rd (u-1)=0) r₀ r₁ np
      (by rw [add_sub_cancel,un]) (by rw [←er,add_sub_cancel,vn]))
  rw [hu,zero_mul] at er
  rw [sub_eq_zero.mp hu,mul_one] at ex
  rw [sub_eq_zero.mp er,mul_one] at ey
  exact ⟨ex,ey⟩

theorem rotate_close {n : ℤ} (p : Aligned D x y m n t l) (q : Aligned D X Y m n t l)
    (rx : D.rd x=D.rd X) (e : x*X=y) :
    D.Lo ((X^m-D.lf (D.rd x^m))-D.lf (D.rd x^m)*(x^m-D.lf (D.rd x^m))) (t+1) := by
  have ab := cyclo_pair D p.shape.cx p.shape.cy p.shape.zm
  rw [←D.lf_zp,←D.lf_zp] at ab
  have et := q.shape.et
  rw [←rx] at et
  apply rotate ab p.shape.et et p.shape.tp
  rw [add_sub_cancel,add_sub_cancel,←zp_mul,e]
  have z := p.shape.zm
  unfold ZS at z
  linear_combination z-ab.sum

end MSW.Place.ZCyclo
