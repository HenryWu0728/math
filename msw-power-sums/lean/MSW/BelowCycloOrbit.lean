module

public import MSW.BelowCycloRotation

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k}
variable {x y X Y u v : R} {a b c m n d t j l : ℕ}
variable {F : Type*} [Field F] {f : R →+* F}

structure Pt (D : Place R k) (a b c : ℕ) (x y : R) : Prop where
  cx : D.rd x^3=1
  cy : D.rd y^3=1
  za : S x y a=0
  zb : S x y b=0
  zc : S x y c=0
  nt : ∀ i : ℕ, 0 < i → x^i=1 → y^i=1 → False

theorem Pt.of_map (hf : Function.Injective f) (cx : D.rd x^3=1) (cy : D.rd y^3=1)
    (p : Exceptional a b c (f x) (f y)) : Pt D a b c x y := by
  have back (i : ℕ) (z : S (f x) (f y) i=0) : S x y i=0 := by
    apply hf
    simpa only [S,map_add,map_pow,map_one,map_zero] using z
  exact ⟨cx,cy,back _ p.za,back _ p.zb,back _ p.zc,fun i hi ex ey =>
    p.nt ⟨i,hi,by rw [←map_pow,ex,map_one],by rw [←map_pow,ey,map_one]⟩⟩

theorem Pt.swap (p : Pt D a b c x y) : Pt D a b c y x :=
  ⟨p.cy,p.cx,by simpa only [S,add_right_comm] using p.za,by simpa only [S,add_right_comm] using p.zb,
    by simpa only [S,add_right_comm] using p.zc,fun i hi ey ex => p.nt i hi ex ey⟩

variable [CharP k 2]

theorem Pt.pair (p : Pt D a b c x y) :
    D.rd x^2=D.rd y ∧ D.rd y^2=D.rd x ∧ D.rd x*D.rd y=1 := by
  have e := Below.reduce D p.za
  have nx := nonzero p.cx
  have ny := nonzero p.cy
  have n1 : D.rd x ≠ 1 := by
    intro h
    rw [h,one_pow,CharTwo.add_self_eq_zero,zero_add] at e
    exact pow_ne_zero _ ny e
  have n2 : D.rd y ≠ 1 := by
    intro h
    rw [h,one_pow,add_right_comm,CharTwo.add_self_eq_zero,zero_add] at e
    exact pow_ne_zero _ nx e
  have ne : D.rd x ≠ D.rd y := by
    intro h
    rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero] at e
    exact one_ne_zero e
  have a := p.cx
  have b := p.cy
  grind

theorem Pt.cycle (p : Pt D a b c x y) (f : R →+* F) (hf : Function.Injective f) (j : ℕ) :
    ∃ u v, Pt D a b c u v ∧ D.rd x=D.rd u ∧ D.rd y=D.rd v ∧ x*u=y ∧
      values j (f u) (f v)=values j (f x) (f y) := by
  obtain ⟨z,ez⟩ := isUnit_iff_dvd_one.mp ((D.un _).mp (nonzero p.cx))
  have rz : D.rd y=D.rd z := by
    apply mul_left_cancel₀ (nonzero p.cx)
    rw [p.pair.2.2,←map_mul,←ez,map_one]
  have ry : D.rd x=D.rd (y*z) := by rw [map_mul,←rz,←sq,p.pair.2.1]
  have sum (i : ℕ) (e : S x y i=0) : S (y*z) z i=0 := by
    have et : (x*z)^i=1 := by rw [←ez,one_pow]
    unfold S at e ⊢
    rw [mul_pow] at et ⊢
    linear_combination z^i*e-et
  have nt (i : ℕ) (hi : 0 < i) (e : (y*z)^i=1) (g : z^i=1) : False := by
    rw [mul_pow,g,mul_one] at e
    apply p.nt i hi _ e
    rw [←mul_one (x^i),←g,←mul_pow,←ez,one_pow,g]
  refine ⟨y*z,z,⟨by rw [←ry,p.cx],by rw [←rz,p.cy],sum _ p.za,sum _ p.zb,sum _ p.zc,nt⟩,
    ry,rz,by linear_combination -y*ez,?_⟩
  have nx : f x ≠ 0 := (map_ne_zero_iff f hf).mpr ((D.un _).mp (nonzero p.cx)).ne_zero
  have fz : f z=1/f x := by
    apply (eq_div_iff nx).mpr
    rw [←map_mul,mul_comm,←ez,map_one]
  rw [map_mul,fz,←mul_div_assoc,mul_one, values_swap,values_div j nx ((map_ne_zero_iff f hf).mpr ((D.un _).mp (nonzero p.cy)).ne_zero)]

variable [CharZero R] [PerfectRing k 2]

theorem same_orbit (D : Place R k) (f : R →+* F) (hf : Function.Injective f)
    (od : Odd d) (jp : 0 < j)
    (odd : ∀ x y, Pt D a b c x y → S x y d=0)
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
    obtain ⟨a,b⟩ := D.lift_equal (edges x y p).shape e.shape (by rw [map_pow,map_pow,rx])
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
  rw [←map_pow D.lf,←map_pow D.lf] at ab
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
    (odd : ∀ x y, Pt D a b c x y → S x y d=0)
    (edge : ∀ x y, Pt D a b c x y → ∃ t, Aligned D (x^j) (y^j) m n t l)
    (p : Pt D a b c x y) (q : Pt D a b c X Y)
    (i : ℕ) : values i (f x) (f y)=values i (f X) (f Y) := by
  obtain ⟨a,b,c⟩ := p.pair
  obtain ⟨A,B,C⟩ := q.pair
  have ne : D.rd X≠1 := by
    intro h
    have e := Below.reduce D q.za
    rw [h,one_pow,CharTwo.add_self_eq_zero,zero_add] at e
    exact pow_ne_zero _ (nonzero q.cy) e
  have nx : D.rd x≠1 := by
    intro h
    have e := Below.reduce D p.za
    rw [h,one_pow,CharTwo.add_self_eq_zero,zero_add] at e
    exact pow_ne_zero _ (nonzero p.cy) e
  have rc : D.rd x=D.rd X ∨ D.rd y=D.rd X := by
    have := p.cx
    have := q.cx
    grind
  rcases rc with h|h
  · exact same_orbit D f hf od jp odd edge p q h (by rw [←a,h,A]) i
  rw [←values_swap i (f x)]
  exact same_orbit D f hf od jp odd edge p.swap q h (by rw [←b,h,A]) i

end MSW.Place.Cyclo
