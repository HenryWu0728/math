module

public import MSW.RecoveryWindow
public import MSW.Bezout

@[expose] public section
noncomputable section
namespace MSW
open MvPolynomial Recovery

/-- The three homogenized power sums. Coordinates 0,1,2,3 are X,Y,Z,t. -/
def form (j : ℕ) (d : ℂ) : P4 :=
  X 0 ^ j + X 1 ^ j + X 2 ^ j - C d * X 3 ^ j

def homogeneousIdeal (a b c : ℕ) (A B C : ℂ) : Ideal P4 :=
  Ideal.span {form a A,form b B,form c C}

namespace Recovery

def H : P4 := X 0 + C 2 * X 1 + C 3 * X 2

theorem form_hom (j : ℕ) (d : ℂ) : (form j d).IsHomogeneous j :=
  (((isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)).add
    (isHomogeneous_X_pow _ _)).sub ((isHomogeneous_X_pow _ _).C_mul d)

theorem H_hom : H.IsHomogeneous 1 :=
  ((isHomogeneous_X _ _).add ((isHomogeneous_X _ _).C_mul _)).add
    ((isHomogeneous_X _ _).C_mul _)

variable {a b c : ℕ} {A B C : ℂ}
  {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  {x y z t : R}

/-- Universal property of the quotient on H = 1. -/
structure Plane (a b c : ℕ) (A B C : ℂ) (x y z t : R) : Prop
    extends Slice a b c A B C 1 2 3 x y z t where
  gen : Algebra.adjoin ℂ ({x,y,z,t} : Set R) = ⊤
  lift : ∀ {S : Type} [CommRing S] [Algebra ℂ S] (u v w s : S),
    Slice a b c A B C 1 2 3 u v w s →
    ∃ h : R →ₐ[ℂ] S, h x=u ∧ h y=v ∧ h z=w ∧ h t=s

theorem Plane.ext (p : Plane a b c A B C x y z t)
    {g h : R →ₐ[ℂ] S} (ex : g x=h x) (ey : g y=h y) (ez : g z=h z) (et : g t=h t) :
    g = h := by
  apply AlgHom.ext_of_adjoin_eq_top p.gen
  intro r hr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> assumption

theorem Plane.window (p : Plane a b c A B C x y z t)
    {q : R →ₐ[ℂ] S} {f : S →ₐ[ℂ] ℂ} (bq : Factor q f) :
    Window a b c A B C 1 2 3 (q x) (q y) (q z) (q t) f := by
  refine ⟨p.toSlice.map q,?_,bq.nil,?_⟩
  · have h := Algebra.adjoin_image ℂ q ({x,y,z,t} : Set R)
    rw [p.gen,Algebra.map_top,q.range_eq_top.mpr bq.onto] at h
    simpa using h
  intro T _ _ u v w s h hu hv hw hs
  obtain ⟨g,gx,gy,gz,gt⟩ := p.lift u v w s h
  let π := Ideal.Quotient.mkₐ ℂ (nilradical T)
  let ρ := (Algebra.ofId ℂ T).comp (f.comp q)
  have e : π.comp g = π.comp ρ := by
    apply p.ext
    · rw [AlgHom.comp_apply,gx]; exact hu
    · rw [AlgHom.comp_apply,gy]; exact hv
    · rw [AlgHom.comp_apply,gz]; exact hw
    · rw [AlgHom.comp_apply,gt]; exact hs
  obtain ⟨d,ed⟩ := bq.descend g (fun r => reduce_iff.mp (DFunLike.congr_fun e r))
  exact ⟨d, (ed x).trans gx, (ed y).trans gy, (ed z).trans gz, (ed t).trans gt⟩

end Recovery
end MSW
