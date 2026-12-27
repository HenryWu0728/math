module

public import MSW.Factors

@[expose] public section

noncomputable section
namespace MSW.Recovery
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  {a b c l m n : ℕ} {A B C : ℂ} {x y z t : R}

def Eqn (j : ℕ) (d : ℂ) (x y z t : R) : Prop :=
  x^j + y^j + z^j = algebraMap ℂ R d * t^j

theorem Eqn.scale {j d} (p : Eqn j d x y z t) (k : R) :
    Eqn j d (x*k) (y*k) (z*k) (t*k) := by
  unfold Eqn at *
  simp only [mul_pow, ← add_mul, ← mul_assoc, p]

theorem Eqn.map {j d} (p : Eqn j d x y z t) (f : R →ₐ[ℂ] S) :
    Eqn j d (f x) (f y) (f z) (f t) := by
  simpa [Eqn] using congrArg f (show x^j+y^j+z^j = algebraMap ℂ R d*t^j from p)

structure Slice (a b c : ℕ) (A B C : ℂ) (l m n : ℕ) (x y z t : R) : Prop where
  ea : Eqn a A x y z t
  eb : Eqn b B x y z t
  ec : Eqn c C x y z t
  plane : l*x + m*y + n*z = 1

theorem Slice.map (p : Slice a b c A B C l m n x y z t) (f : R →ₐ[ℂ] S) :
    Slice a b c A B C l m n (f x) (f y) (f z) (f t) :=
  ⟨p.ea.map f,p.eb.map f,p.ec.map f,by simpa using congrArg f p.plane⟩

abbrev reduce (S : Type) [CommRing S] := Ideal.Quotient.mk (nilradical S)

omit [Algebra ℂ S] in
theorem reduce_iff {x y : S} : reduce S x = reduce S y ↔ IsNilpotent (x-y) :=
  Ideal.Quotient.eq.trans mem_nilradical

omit [Algebra ℂ S] in
theorem reduce_zero {x : S} : reduce S x = 0 ↔ IsNilpotent x :=
  Ideal.Quotient.eq_zero_iff_mem.trans mem_nilradical

/-- Universal local equations in the plane lx+my+nz=1. -/
structure Window (a b c : ℕ) (A B C : ℂ) (l m n : ℕ) (x y z t : R)
    (f : R →ₐ[ℂ] ℂ) : Prop extends Slice a b c A B C l m n x y z t where
  gen : Algebra.adjoin ℂ ({x,y,z,t} : Set R) = ⊤
  nil : ∀ r, f r = 0 → IsNilpotent r
  lift : ∀ {S : Type} [CommRing S] [Algebra ℂ S] (u v w s : S),
    Slice a b c A B C l m n u v w s →
    reduce S u = reduce S (algebraMap ℂ S (f x)) →
    reduce S v = reduce S (algebraMap ℂ S (f y)) →
    reduce S w = reduce S (algebraMap ℂ S (f z)) →
    reduce S s = reduce S (algebraMap ℂ S (f t)) →
    ∃ h : R →ₐ[ℂ] S, h x=u ∧ h y=v ∧ h z=w ∧ h t=s

variable {f : R →ₐ[ℂ] ℂ}

theorem Window.unit (p : Window a b c A B C l m n x y z t f) (r : R) (h : f r ≠ 0) :
    IsUnit r := unit_of_nil h (p.nil _ (by simp))

end MSW.Recovery
