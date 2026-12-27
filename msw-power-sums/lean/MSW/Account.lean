module

public import MSW.RecoveryPoints
public import MSW.Change
public import MSW.Coord
public import MSW.Cube
public import MSW.Affine

/-! The contribution of each local factor to the section length and
to the order of t, before and after saturation by XYZ. -/

@[expose] public section
noncomputable section
namespace MSW.Recovery

variable {a b c : ℕ} {A B C ω : ℂ}

/-- Length of a local factor. -/
def weight (i : Idx a b c A B C) : ℕ :=
  match i with
  | .inl _ => 1
  | .inr (.inl _) => a*b
  | .inr (.inr _) => mu a b c

/-- Contribution to the stabilization index. Only the coordinate
points at infinity are removed by saturation. -/
def bound (i : Idx a b c A B C) (sat : Bool) : ℕ :=
  match i with
  | .inl _ => 0
  | .inr (.inl _) => if sat then 0 else a+b-a.gcd b
  | .inr (.inr _) => cubeIndex a b c

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {x y z t : R} {f : R →ₐ[ℂ] ℂ} {l m n : ℕ}

private theorem last_ne (p : Window a b c A B C l m n x y z t f)
    (hx : f z = 0 → f x = 0) (hy : f z = 0 → f y = 0) : f z ≠ 0 := by
  intro hz
  have eq := (p.toSlice.map f).plane
  simp [hx hz,hy hz,hz] at eq

omit [Algebra ℂ R] in
private theorem unit_order {i : R} (hi : z*i=1) {k : ℕ}
    (e : ∀ j : ℕ, (t*i)^j=0 ↔ k ≤ j) (j : ℕ) : t^j=0 ↔ k ≤ j := by
  rw [←e j,mul_pow,((IsUnit.of_mul_eq_one_right z hi).pow j).mul_left_eq_zero]

variable [FiniteDimensional ℂ R]

private theorem at_coord (d : Data a b c ω) (g : General a b c A B C)
    (p : Window a b c A B C l m n x y z t f)
    (odd : ¬ 2 ∣ a*b*c) (ht : f t = 0) (hy : f y = 0) (he : f x + f z = 0) :
    Module.finrank ℂ R = a*b ∧ (∀ k : ℕ, t^k=0 ↔ a+b-a.gcd b ≤ k) := by
  rw [←even_iff_two_dvd,Nat.not_even_iff_odd,Nat.odd_mul,Nat.odd_mul] at odd
  have hx := add_eq_zero_iff_eq_neg.mp he
  have hz := last_ne p (fun e => by simp [hx,e]) (fun _ => hy)
  obtain ⟨i,hi,Q,ex,ey,et⟩ := p.chart (u:=-1) (v:=0)
    (by rw [hx,neg_one_mul]) (by rw [hy,zero_mul]) hz ht
  obtain ⟨h,e⟩ := coordinate_chart d.ha d.ab d.bc odd.1.1 odd.1.2 odd.2
    g.hA g.hB g.hAB f p.unit ex ey et Q
  exact ⟨h,unit_order hi e⟩

private theorem at_cube (d : Data a b c ω) (g : General a b c A B C)
    (p : Window a b c A B C l m n x y z t f)
    (h3 : ¬ 3 ∣ a*b*c) (ht : f t = 0) (hx : f x = f z*ω) (hy : f y = f z*ω^2) :
    Module.finrank ℂ R = mu a b c ∧ (∀ k : ℕ, t^k=0 ↔ cubeIndex a b c ≤ k) ∧
      f (x*y*z) ≠ 0 := by
  have hz := last_ne p (fun e => by simp [hx,e]) (fun e => by simp [hy,e])
  obtain ⟨i,hi,Q,ex,ey,et⟩ := p.chart (u:=ω) (v:=ω^2)
    (by rw [hx,mul_comm]) (by rw [hy,mul_comm]) hz ht
  obtain ⟨h,e⟩ := cube_chart d.ha d.ab d.bc h3 d.hw d.nw g.hA g.hB g.hgen Q f p.unit ex ey et
  refine ⟨h,unit_order hi e,?_⟩
  have hw : ω ≠ 0 := by
    intro eq
    have H := d.hw
    simp [eq] at H
  simp [hx,hy,hz,hw]

/-- Local lengths and exact powers of t on the surviving factors.
The parameter `sat` selects saturation by the product of the three
spatial coordinates. Affine factors always have invertible t. -/
theorem account (d : Data a b c ω) (g : General a b c A B C)
    (p : Window a b c A B C 1 2 3 x y z t f)
    {i : Idx a b c A B C} (h : Kind ω i (f x) (f y) (f z) (f t)) :
    Module.finrank ℂ R = weight i ∧ ∀ (sat : Bool) (k : ℕ),
      (f t = 0 → f (if sat then x*y*z else 1) ≠ 0 → t^k = 0) ↔ bound i sat ≤ k := by
  rcases i with i | i | i
  · have hn : f t ≠ 0 := h
    exact ⟨affine_length d.ha d.ab d.bc g p hn,fun sat k =>
      ⟨fun _ => Nat.zero_le _,fun _ e => (hn e).elim⟩⟩
  · simp only [Kind] at h
    obtain ⟨ht,H⟩ := h
    have local_data : Module.finrank ℂ R = a*b ∧ (∀ k : ℕ, t^k=0 ↔ a+b-a.gcd b ≤ k) ∧
        f (x*y*z)=0 := by
      rcases H with ⟨hx,he⟩ | ⟨hy,he⟩ | ⟨hz,he⟩
      · obtain ⟨len,e⟩ := at_coord d g p.sw i.property ht hx he
        exact ⟨len,e,by simp [hx]⟩
      · obtain ⟨len,e⟩ := at_coord d g p i.property ht hy he
        exact ⟨len,e,by simp [hy]⟩
      · obtain ⟨len,e⟩ := at_coord d g p.cyc i.property ht hz ((add_comm _ _).trans he)
        exact ⟨len,e,by simp [hz]⟩
    obtain ⟨len,e,zero⟩ := local_data
    refine ⟨len,?_⟩
    intro sat k
    cases sat <;> simp [bound,ht,zero,e k]
  · simp only [Kind] at h
    obtain ⟨ht,H⟩ := h
    have local_data : Module.finrank ℂ R = mu a b c ∧
        (∀ k : ℕ, t^k=0 ↔ cubeIndex a b c ≤ k) ∧ f (x*y*z) ≠ 0 := by
      rcases H with ⟨hx,hy⟩|⟨hx,hy⟩
      · exact at_cube d g p i.property ht hx hy
      · rw [mul_comm x y]
        exact at_cube d g p.sw i.property ht hy hx
    obtain ⟨len,e,nz⟩ := local_data
    refine ⟨len,?_⟩
    intro sat k
    have ns : f (if sat then x*y*z else 1) ≠ 0 := by
      split
      · exact nz
      · rw [map_one]; exact one_ne_zero
    exact ⟨fun H => (e k).mp (H ht ns),fun H _ _ => (e k).mpr H⟩

end MSW.Recovery
