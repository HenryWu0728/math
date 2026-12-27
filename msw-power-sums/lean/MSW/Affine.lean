module

public import MSW.RecoveryWindow
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
namespace MSW.Recovery

/-! # The length at a simple affine point

Replace each Jacobian entry by a divided difference. This gives an exact
linear system over the local algebra for the differences between the
normalized coordinates and their residues.
-/

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {a b c : ℕ} {A B C : ℂ} {x y z t : R}

omit [Algebra ℂ R] in
private theorem nonsingular {u v w p q r l m n : R}
    (h : IsUnit (alt u v w p q r l m n))
    (e₁ : u*x + v*y + w*z = 0)
    (e₂ : p*x + q*y + r*z = 0)
    (e₃ : l*x + m*y + n*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨h.mul_right_eq_zero.mp ?_,h.mul_right_eq_zero.mp ?_,h.mul_right_eq_zero.mp ?_⟩
  · unfold alt
    linear_combination (q*n-r*m)*e₁ + (w*m-v*n)*e₂ + (v*r-w*q)*e₃
  · unfold alt
    linear_combination (r*l-p*n)*e₁ + (u*n-w*l)*e₂ + (w*p-u*r)*e₃
  · unfold alt
    linear_combination (p*m-q*l)*e₁ + (v*l-u*m)*e₂ + (u*q-v*p)*e₃

private def secant (f : R →ₐ[ℂ] ℂ) (n : ℕ) (x : R) : R :=
  ∑ i ∈ Finset.range n, x^i * (algebraMap ℂ R (f x))^(n-1-i)

private theorem secant_residue (f : R →ₐ[ℂ] ℂ) (n : ℕ) (x : R) :
    f (secant f n x) = n * f x^(n-1) := by
  simp only [secant,map_sum,map_mul,map_pow,AlgHom.commutes,Algebra.algebraMap_self_apply,
    geom_sum₂_self]

private theorem secant_eq (f : R →ₐ[ℂ] ℂ) (h : Eqn a A x y z 1) :
    secant f a x * (x - algebraMap ℂ R (f x)) +
    secant f a y * (y - algebraMap ℂ R (f y)) +
    secant f a z * (z - algebraMap ℂ R (f z)) = 0 := by
  have hr : f x^a+f y^a+f z^a = A := by simpa [Eqn] using h.map f
  have hh : x^a+y^a+z^a = algebraMap ℂ R A := by simpa [Eqn] using h
  have eq := congrArg (algebraMap ℂ R) hr
  rw [map_add,map_add,map_pow,map_pow,map_pow] at eq
  simp only [secant,geom_sum₂_mul]
  linear_combination hh - eq

private theorem scaled_point (ha : 0<a) (hab : a<b) (hbc : b<c)
    (gen : General a b c A B C) (f : R →ₐ[ℂ] ℂ) (unit : ∀ r, f r ≠ 0 → IsUnit r)
    (ea : Eqn a A x y z 1) (eb : Eqn b B x y z 1) (ec : Eqn c C x y z 1) :
    x = algebraMap ℂ R (f x) ∧ y = algebraMap ℂ R (f y) ∧ z = algebraMap ℂ R (f z) := by
  have hj := (gen.simple (f x) (f y) (f z) (by simpa [Eqn] using ea.map f)
    (by simpa [Eqn] using eb.map f) (by simpa [Eqn] using ec.map f)).2
  have hd : IsUnit (alt (secant f a x) (secant f a y) (secant f a z)
      (secant f b x) (secant f b y) (secant f b z)
      (secant f c x) (secant f c y) (secant f c z)) := by
    apply unit
    simp only [alt,map_add,map_mul,map_sub,secant_residue]
    have hn : (a:ℂ)*b*c ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos ha (ha.trans hab))
        (ha.trans (hab.trans hbc)))
    convert mul_ne_zero hn hj using 2
    unfold jac alt
    ring
  simpa only [sub_eq_zero] using nonsingular hd (secant_eq f ea) (secant_eq f eb) (secant_eq f ec)

/-- Every local factor with invertible t has length one on the chosen open set. -/
theorem affine_length [FiniteDimensional ℂ R] {f : R →ₐ[ℂ] ℂ}
    (ha : 0<a) (hab : a<b) (hbc : b<c) (gen : General a b c A B C)
    (p : Window a b c A B C 1 2 3 x y z t f) (ht : f t ≠ 0) :
    Module.finrank ℂ R = 1 := by
  obtain ⟨s,hs⟩ := (p.unit _ ht).exists_right_inv
  have ea := p.ea.scale s
  have eb := p.eb.scale s
  have ec := p.ec.scale s
  rw [hs] at ea eb ec
  obtain ⟨ex,ey,ez⟩ := scaled_point ha hab hbc gen f p.unit ea eb ec
  let g := (IsScalarTower.toAlgHom ℂ ℂ R).comp f
  change x*s = g (x*s) at ex
  change y*s = g (y*s) at ey
  change z*s = g (z*s) at ez
  have hplane : x*s + 2*(y*s) + 3*(z*s) = s := by
    have e : x + 2*y + 3*z = 1 := by simpa using p.plane
    linear_combination s*e
  have gs : g s = s := by
    conv => lhs; rw [← hplane]
    rw [map_add,map_add,map_mul g 2,map_mul g 3,map_ofNat,map_ofNat,←ex,←ey,←ez,hplane]
  have fixed (r : R) (e : r*s = g (r*s)) : r = g r := by
    rw [map_mul,gs] at e
    exact ((IsUnit.mul_iff.mp (show IsUnit (t*s) by rw [hs];exact isUnit_one)).2).mul_right_cancel e
  have eid : AlgHom.id ℂ R = g := by
    apply AlgHom.ext_of_adjoin_eq_top p.gen
    intro r hr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact fixed _ ex
    · exact fixed _ ey
    · exact fixed _ ez
    · exact fixed r (by rw [hs,map_one])
  have inv : Function.LeftInverse (algebraMap ℂ R) f :=
    fun r => (DFunLike.congr_fun eid r).symm
  have sur : Function.Surjective f := fun k => ⟨algebraMap ℂ R k,by simp⟩
  exact (AlgEquiv.ofBijective f ⟨inv.injective,sur⟩).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self ℂ)

end MSW.Recovery
