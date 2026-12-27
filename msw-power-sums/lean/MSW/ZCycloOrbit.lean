module

public import MSW.ZCycloLift
public import MSW.ZCycloPoints

/-!
After a possible swap, the ordered residue pairs agree. Of the three cyclic
representatives, one has the required leading term, so uniqueness of lifting applies.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k}
variable {x y X Y u v : R} {a b c m n d : ℤ} {t j l : ℕ}
variable {F : Type*} [Field F] {f : R →+* F}
variable [CharP k 2] [CharZero R] [PerfectRing k 2]

theorem same_orbit (D : Place R k) (f : R →+* F) (hf : Function.Injective f)
    (od : Odd d) (jp : 0 < j)
    (odd : ∀ x y, Pt D a b c x y → ZS x y d=0)
    (edge : ∀ x y, Pt D a b c x y → ∃ t, Aligned D (x^j) (y^j) m n t l)
    (p : Pt D a b c x y) (q : Pt D a b c X Y) (rx : D.rd x=D.rd X) (ry : D.rd y=D.rd Y)
    (i : ℕ) : values i (f x) (f y)=values i (f X) (f Y) := by
  obtain ⟨t,e⟩ := edge X Y q
  have edges (x y : R) (p : Pt D a b c x y) : Aligned D (x^j) (y^j) m n t l := by
    obtain ⟨s,a⟩ := edge x y p
    have : s=t := by have := a.edge;have := e.edge;omega
    exact this ▸ a
  have finish (x y : R) (p : Pt D a b c x y) (rx : D.rd x=D.rd X) (ry : D.rd y=D.rd Y)
      (close : D.Lo ((x^j)^m-(X^j)^m) (t+1)) :
      values i (f x) (f y)=values i (f X) (f Y) := by
    obtain ⟨a,b⟩ := lift_equal D (edges x y p).shape e.shape (by rw [map_pow,map_pow,rx])
      (by rw [map_pow,map_pow,ry]) close
    obtain ⟨h,g⟩ := pullback od rx ry (nonzero q.cx) (nonzero q.cy) (odd x y p) (odd X Y q) jp a b
    rw [h,g]
  obtain ⟨u,v,p',ru,rv,ux,vu⟩ := p.cycle f hf i
  obtain ⟨u',v',p'',ru',rv',ux',vu'⟩ := p'.cycle f hf i
  have a := edges x y p
  have a' := edges u v p'
  have a'' := edges u' v' p''
  have rot := rotate_close a a' (by rw [map_pow,map_pow,ru]) (by rw [←mul_pow,ux])
  have rot' := rotate_close a' a'' (by rw [map_pow,map_pow,ru']) (by rw [←mul_pow,ux'])
  have r₁ : D.rd (x^j)=D.rd (X^j) := by rw [map_pow,map_pow,rx]
  have r₂ : D.rd (u^j)=D.rd (x^j) := by rw [map_pow,map_pow,ru]
  rw [r₂] at rot'
  have et := e.shape.et
  have el := e.lead
  rw [←r₁] at et el
  have ab := cyclo_pair D a.shape.cx a.shape.cy a.shape.zm
  rw [←D.lf_zp,←D.lf_zp] at ab
  rcases cube_close ab et a.shape.et el a.lead with h|h|h
  · exact finish x y p rx ry (h.neg.as_eq (by ring))
  · rw [←vu]
    exact finish u v p' (ru.symm.trans rx) (rv.symm.trans ry)
      ((rot.sub h).as_eq (by ring))
  · rw [←vu,←vu']
    rw [←ab.sq] at h
    exact finish u' v' p'' (ru'.symm.trans (ru.symm.trans rx)) (rv'.symm.trans (rv.symm.trans ry))
      (((rot'.add (rot.left (D.lf (D.rd (x^j)^m)))).sub h).as_eq (by ring))

theorem orbit (D : Place R k) (f : R →+* F) (hf : Function.Injective f)
    (od : Odd d) (jp : 0 < j)
    (odd : ∀ x y, Pt D a b c x y → ZS x y d=0)
    (edge : ∀ x y, Pt D a b c x y → ∃ t, Aligned D (x^j) (y^j) m n t l)
    (p : Pt D a b c x y) (q : Pt D a b c X Y)
    (i : ℕ) : values i (f x) (f y)=values i (f X) (f Y) := by
  obtain ⟨a,b,c⟩ := p.pair
  obtain ⟨A,B,C⟩ := q.pair
  have ne : D.rd X≠1 := by
    intro h
    have e := reduction D q.za
    rw [h,one_zpow,CharTwo.add_self_eq_zero,zero_add] at e
    exact zpow_ne_zero _ (nonzero q.cy) e
  have nx : D.rd x≠1 := by
    intro h
    have e := reduction D p.za
    rw [h,one_zpow,CharTwo.add_self_eq_zero,zero_add] at e
    exact zpow_ne_zero _ (nonzero p.cy) e
  have rc : D.rd x=D.rd X ∨ D.rd y=D.rd X := by
    have := p.cx
    have := q.cx
    grind
  rcases rc with h|h
  · exact same_orbit D f hf od jp odd edge p q h (by rw [←a,h,A]) i
  rw [←values_swap i (f x)]
  exact same_orbit D f hf od jp odd edge p.swap q h (by rw [←b,h,A]) i

end MSW.Place.ZCyclo
