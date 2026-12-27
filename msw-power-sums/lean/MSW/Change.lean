module

public import MSW.RecoveryWindow
public import MSW.Chart

/-! Permuting the spatial coordinates and passing from the affine
section to the standard chart with last spatial coordinate one. -/

@[expose] public section

noncomputable section
namespace MSW.Recovery
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  {a b c l m n : ℕ} {A B C : ℂ} {x y z t i : R} {f : R →ₐ[ℂ] ℂ}

theorem Eqn.cyc {j d} (p : Eqn j d x y z t) : Eqn j d y z x t := by
  unfold Eqn at *
  rw [add_comm _ (x^j),←add_assoc,p]

theorem Eqn.sw {j d} (p : Eqn j d x y z t) : Eqn j d y x z t := by
  unfold Eqn at *
  rw [add_comm (y^j) (x^j),p]

theorem Slice.cyc (p : Slice a b c A B C l m n x y z t) :
    Slice a b c A B C m n l y z x t :=
  ⟨p.ea.cyc,p.eb.cyc,p.ec.cyc,by rw [add_comm _ (↑l*x),←add_assoc,p.plane]⟩

theorem Slice.sw (p : Slice a b c A B C l m n x y z t) :
    Slice a b c A B C m l n y x z t :=
  ⟨p.ea.sw,p.eb.sw,p.ec.sw,by rw [add_comm (↑m*y) (↑l*x),p.plane]⟩

theorem Window.cyc (p : Window a b c A B C l m n x y z t f) :
    Window a b c A B C m n l y z x t f := by
  refine ⟨p.toSlice.cyc,?_,p.nil,?_⟩
  · rw [Set.insert_comm z x,Set.insert_comm y x,p.gen]
  · intro S _ _ u v w s P hu hv hw hs
    obtain ⟨g,gx,gy,gz,gt⟩ := p.lift w u v s P.cyc.cyc hw hu hv hs
    exact ⟨g,gy,gz,gx,gt⟩

theorem Window.sw (p : Window a b c A B C l m n x y z t f) :
    Window a b c A B C m l n y x z t f := by
  refine ⟨p.toSlice.sw,?_,p.nil,?_⟩
  · rw [Set.insert_comm y x,p.gen]
  · intro S _ _ u v w s P hu hv hw hs
    obtain ⟨g,gx,gy,gz,gt⟩ := p.lift v u w s P.sw hv hu hw hs
    exact ⟨g,gy,gx,gz,gt⟩

private theorem inverse_mem [FiniteDimensional ℂ R] {D : Subalgebra ℂ R}
    (h : z*i=1) (hi : i ∈ D) : z ∈ D := by
  let L := LinearMap.mulLeft ℂ (⟨i,hi⟩ : D)
  have unit := IsUnit.of_mul_eq_one_right z h
  have inj : Function.Injective L := by
    intro a b hab
    apply Subtype.ext
    exact unit.mul_left_cancel (congrArg D.val hab)
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective inj 1
  have hz : (w : R) = z := by
    apply unit.mul_left_cancel
    rw [mul_comm i z,h]
    exact congrArg D.val hw
  exact hz ▸ w.property

private theorem chart_gen [FiniteDimensional ℂ R]
    (p : Window a b c A B C l m n x y z t f) (hi : z*i=1) :
    Algebra.adjoin ℂ ({x*i,y*i,t*i} : Set R) = ⊤ := by
  let D := Algebra.adjoin ℂ ({x*i,y*i,t*i} : Set R)
  have hx : x*i ∈ D := Algebra.subset_adjoin (by simp)
  have hy : y*i ∈ D := Algebra.subset_adjoin (by simp)
  have ht : t*i ∈ D := Algebra.subset_adjoin (by simp)
  have hi' : i = l*(x*i) + m*(y*i) + n := by
    rw [←mul_assoc,←mul_assoc,←add_mul]
    linear_combination -i*p.plane + n*hi
  have hz : z ∈ D := by
    apply inverse_mem hi
    rw [hi']
    exact D.add_mem (D.add_mem (D.mul_mem (D.natCast_mem _) hx)
      (D.mul_mem (D.natCast_mem _) hy)) (D.natCast_mem _)
  have lift (r : R) (hr : r*i ∈ D) : r ∈ D := by
    have H := D.mul_mem hr hz
    rwa [mul_assoc,mul_comm i z,hi,mul_one] at H
  apply top_unique
  rw [←p.gen]
  apply Algebra.adjoin_le
  intro r hr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact lift _ hx
  · exact lift _ hy
  · exact hz
  · exact lift _ ht

private theorem normalize {u v w : ℂ} {U V : S}
    (hp : l*(u*w) + m*(v*w) + n*w = 1)
    (hu : IsNilpotent (U - algebraMap ℂ S u))
    (hv : IsNilpotent (V - algebraMap ℂ S v)) :
    ∃ k : S, (l*U + m*V + n)*k = 1 ∧ reduce S k = reduce S (algebraMap ℂ S w) := by
  let P : ℂ := l*u + m*v + n
  let D : S := l*U + m*V + n
  have eP : P*w=1 := by unfold P; rw [add_mul,add_mul,mul_assoc,mul_assoc,hp]
  have hp' : P ≠ 0 := by intro h; simp [h] at eP
  have eD : reduce S D = reduce S (algebraMap ℂ S P) := by
    simp only [D,P,map_add,map_mul,map_natCast,reduce_iff.mpr hu,reduce_iff.mpr hv]
  have hD := unit_of_nil hp' (reduce_iff.mp eD)
  obtain ⟨k,hk⟩ := hD.exists_right_inv
  refine ⟨k,hk,?_⟩
  apply (hD.map (reduce S)).mul_left_cancel
  rw [←map_mul,hk,eD,←map_mul,←map_mul,eP,map_one,map_one,map_one]

private theorem chart_lift (p : Window a b c A B C l m n x y z t f)
    {u v : ℂ} (hx : f x = u * f z) (hy : f y = v * f z) (ht : f t = 0)
    (hi : z*i=1) (U V T : S)
    (hu : IsNilpotent (U - algebraMap ℂ S u))
    (hv : IsNilpotent (V - algebraMap ℂ S v)) (hT : IsNilpotent T)
    (ea : U^a + V^a + 1 = algebraMap ℂ S A * T^a)
    (eb : U^b + V^b + 1 = algebraMap ℂ S B * T^b)
    (ec : U^c + V^c + 1 = algebraMap ℂ S C * T^c) :
    ∃ g : R →ₐ[ℂ] S, g (x*i) = U ∧ g (y*i) = V ∧ g (t*i) = T := by
  have plane := (p.toSlice.map f).plane
  rw [hx,hy] at plane
  obtain ⟨k,hk,hk'⟩ := normalize plane hu hv
  have scale (j : ℕ) (d : ℂ) (e : U^j+V^j+1=algebraMap ℂ S d*T^j) :
      Eqn j d (U*k) (V*k) k (T*k) := by
    have q : Eqn j d U V 1 T := by simpa only [Eqn,one_pow] using e
    simpa only [one_mul] using q.scale k
  have sl : Slice a b c A B C l m n (U*k) (V*k) k (T*k) := by
    refine ⟨scale _ _ ea,scale _ _ eb,scale _ _ ec,?_⟩
    rw [add_mul,add_mul,mul_assoc,mul_assoc] at hk
    exact hk
  obtain ⟨g,gx,gy,gz,gt⟩ := p.lift _ _ _ _ sl
    (by rw [hx,map_mul,map_mul,map_mul,reduce_iff.mpr hu,hk'])
    (by rw [hy,map_mul,map_mul,map_mul,reduce_iff.mpr hv,hk']) hk'
    (by rw [ht,map_zero,map_zero,map_mul,reduce_zero.mpr hT,zero_mul])
  have gi : k*g i=1 := by rw [←gz,←map_mul,hi,map_one]
  exact ⟨g,by rw [map_mul,gx,mul_assoc,gi,mul_one],by rw [map_mul,gy,mul_assoc,gi,mul_one],
    by rw [map_mul,gt,mul_assoc,gi,mul_one]⟩

/-- Recenter the local section on the standard affine chart. The
third coordinate is a unit, so rescaling preserves every power's
vanishing or nonvanishing. -/
theorem Window.chart [FiniteDimensional ℂ R] (p : Window a b c A B C l m n x y z t f)
    {u v : ℂ} (hx : f x = u * f z) (hy : f y = v * f z) (hz : f z ≠ 0) (ht : f t = 0) :
    ∃ i : R, z*i = 1 ∧ Chart a b c A B C u v (x*i) (y*i) (t*i) ∧
      f (x*i) = u ∧ f (y*i) = v ∧ f (t*i) = 0 := by
  obtain ⟨i,hi⟩ := (p.unit z hz).exists_right_inv
  have ex : f (x*i)=u := by rw [map_mul,hx,mul_assoc,←map_mul,hi,map_one,mul_one]
  have ey : f (y*i)=v := by rw [map_mul,hy,mul_assoc,←map_mul,hi,map_one,mul_one]
  have et : f (t*i)=0 := by rw [map_mul,ht,zero_mul]
  refine ⟨i,hi,?_,ex,ey,et⟩
  refine ⟨p.nil _ (by simp [ex]),p.nil _ (by simp [ey]),p.nil _ et,?_,?_,?_,chart_gen p hi,?_⟩
  · simpa only [Eqn,hi,one_pow] using p.ea.scale i
  · simpa only [Eqn,hi,one_pow] using p.eb.scale i
  · simpa only [Eqn,hi,one_pow] using p.ec.scale i
  · intro S _ _ U V T
    exact chart_lift p hx hy ht hi U V T

end MSW.Recovery
