module

public import MSW.EnumerateReps
public import MSW.AvoidPlane

@[expose] public section
noncomputable section
namespace MSW.Recovery
open Reps

variable {a b c : ℕ} {A B C ω : ℂ}

private theorem represented (d : Data a b c ω) {x y z t : ℂ}
    (h : Slice a b c A B C 1 2 3 x y z t) :
    ∃ (i : Idx a b c A B C) (s : ℂ), x = (row ω i).x*s ∧ y = (row ω i).y*s ∧
      z = (row ω i).z*s ∧ t = (row ω i).t*s := by
  by_cases ht : t = 0
  · subst t
    have nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
      by_contra! e
      have hp := h.plane
      rw [e.1,e.2.1,e.2.2] at hp
      simp at hp
    have zero (j : ℕ) (hj : 0<j) (D : ℂ) (he : Eqn j D x y z 0) :
        x^j+y^j+z^j=0 := by simpa [Eqn,zero_pow hj.ne'] using he
    rcases (d.zeros x y z nz).mp ⟨zero a d.ha A h.ea,zero b (d.ha.trans d.ab) B h.eb,
      zero c ((d.ha.trans d.ab).trans d.bc) C h.ec⟩ with ⟨h2,r⟩|⟨h3,r⟩
    · rcases r with ⟨hx,hy⟩|⟨hy,hx⟩|⟨hz,hx⟩
      · exact ⟨.inr (.inl ⟨0,h2⟩),z,by simp [row,hx,eq_neg_of_add_eq_zero_left hy]⟩
      · exact ⟨.inr (.inl ⟨1,h2⟩),z,by simp [row,hy,eq_neg_of_add_eq_zero_left hx]⟩
      · exact ⟨.inr (.inl ⟨2,h2⟩),y,by simp [row,hz,eq_neg_of_add_eq_zero_left hx]⟩
    · rcases r with ⟨hx,hy⟩|⟨hx,hy⟩
      · exact ⟨.inr (.inr ⟨0,h3⟩),z,by simp [row,hx,hy,mul_comm z]⟩
      · exact ⟨.inr (.inr ⟨1,h3⟩),z,by simp [row,hx,hy,mul_comm z]⟩
  have aff (j : ℕ) (D : ℂ) (he : Eqn j D x y z t) :
      (x*t⁻¹)^j+(y*t⁻¹)^j+(z*t⁻¹)^j=D := by
    simpa [Eqn,mul_inv_cancel₀ ht] using he.scale t⁻¹
  let r : fiber a b c A B C := ⟨(x*t⁻¹,y*t⁻¹,z*t⁻¹),aff a A h.ea,aff b B h.eb,aff c C h.ec⟩
  exact ⟨.inl r,t,by simp [row,r,mul_assoc,inv_mul_cancel₀ ht]⟩

variable {R : Type} [CommRing R] [Algebra ℂ R] {x y z t : R}

private theorem realize (d : Data a b c ω) (g : General a b c A B C)
    (p : Plane a b c A B C x y z t) (i : Idx a b c A B C) :
    ∃ (f : R →ₐ[ℂ] ℂ) (s : ℂ), s ≠ 0 ∧ f x = (row ω i).x*s ∧ f y = (row ω i).y*s ∧
      f z = (row ω i).z*s ∧ f t = (row ω i).t*s := by
  obtain ⟨ha,hb,hc,nz⟩ := equations d i
  have ne := avoid_plane d g ha hb hc nz
  let v := row ω i
  let s := (v.x+2*v.y+3*v.z)⁻¹
  have hp : Slice a b c A B C 1 2 3 (v.x*s) (v.y*s) (v.z*s) (v.t*s) := by
    refine ⟨ha.scale s,hb.scale s,hc.scale s,?_⟩
    norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul]
    rw [← mul_assoc,← mul_assoc,← add_mul,← add_mul]
    exact mul_inv_cancel₀ ne
  obtain ⟨f,hf⟩ := p.lift _ _ _ _ hp
  exact ⟨f,s,inv_ne_zero ne,hf⟩

/-- Complex points on the slice, partitioned into the ordered affine
fiber, coordinate points and cube-root points. -/
theorem enumerate (d : Data a b c ω) (g : General a b c A B C)
    (p : Plane a b c A B C x y z t) :
    ∃ e : Idx a b c A B C ≃ (R →ₐ[ℂ] ℂ), ∀ i, Kind ω i (e i x) (e i y) (e i z) (e i t) := by
  choose f s ns fx fy fz ft using realize d g p
  have injective : Function.Injective f := by
    intro i j eq
    apply projective_inj d (ns i) (ns j)
    · rw [← fx,← fx,eq]
    · rw [← fy,← fy,eq]
    · rw [← fz,← fz,eq]
    · rw [← ft,← ft,eq]
  have surjective : Function.Surjective f := by
    intro u
    have hu := p.toSlice.map u
    obtain ⟨i,r,rx,ry,rz,rt⟩ := represented d hu
    have h : r=s i := by
      have e1 := hu.plane
      have e2 := (p.toSlice.map (f i)).plane
      rw [rx,ry,rz] at e1
      rw [fx,fy,fz] at e2
      linear_combination s i*e1 - r*e2
    subst r
    exact ⟨i,p.ext ((fx _).trans rx.symm) ((fy _).trans ry.symm) ((fz _).trans rz.symm)
      ((ft _).trans rt.symm)⟩
  refine ⟨Equiv.ofBijective f ⟨injective,surjective⟩,fun i => ?_⟩
  change Kind ω i (f i x) (f i y) (f i z) (f i t)
  rw [fx,fy,fz,ft]
  exact tag i ω _ (ns i)

end MSW.Recovery
