module

public import CKW.Regular

@[expose] public section

noncomputable section
namespace CKW
open RingTheory RingTheory.Sequence
variable {R : Type*} [CommRing R] [IsDomain R]
variable {A B C : R}

/-- Cancellation of the socle in a quotient by a regular pair. -/
lemma socle {x y z f : R}
    (ha : A ≠ 0) (hab : ∀ u, A ∣ B*u → A ∣ u)
    (hxa : ∀ u, x ∣ A*u → x ∣ u) (hxy : ∀ u, x ∣ y*u → x ∣ u)
    (hz : ∀ u, z*u ∈ Ideal.span {x,y} → u ∈ Ideal.span {x,y})
    (hx : x ≠ 0)
    (e1 : x*f ∈ Ideal.span {A,B}) (e2 : y*f ∈ Ideal.span {A,B})
    (e3 : z*f ∈ Ideal.span {A,B}) : f ∈ Ideal.span {A,B} := by
  obtain ⟨a,b,h1⟩ := Ideal.mem_span_pair.mp e1
  obtain ⟨c,d,h2⟩ := Ideal.mem_span_pair.mp e2
  obtain ⟨r,s,h3⟩ := Ideal.mem_span_pair.mp e3
  obtain ⟨k,hk⟩ := hab (x*d-y*b) ⟨y*a-x*c,by linear_combination x*h2-y*h1⟩
  obtain ⟨l,hl⟩ := hab (x*s-z*b) ⟨z*a-x*r,by linear_combination x*h3-z*h1⟩
  obtain ⟨m,hm⟩ := hab (y*s-z*d) ⟨z*c-y*r,by linear_combination y*h3-z*h2⟩
  have hc : z*k ∈ Ideal.span {x,y} := by
    refine Ideal.mem_span_pair.mpr ⟨-m,l,?_⟩
    apply mul_left_cancel₀ ha
    linear_combination x*hm-y*hl+z*hk
  obtain ⟨u,v,h⟩ := Ideal.mem_span_pair.mp (hz _ hc)
  obtain ⟨w,hw⟩ := hxy (b+A*v) ⟨d-A*u,by linear_combination -hk+A*h⟩
  obtain ⟨q,hq⟩ := hxa (a-B*v) ⟨f-B*w,by linear_combination h1-B*hw⟩
  refine Ideal.mem_span_pair.mpr ⟨q,w,?_⟩
  apply mul_left_cancel₀ hx
  linear_combination h1-B*hw-A*hq

omit [IsDomain R] in
lemma descend {x : R} (I : Ideal R) {n : ℕ} (f : R) (h : x^n*f ∈ I)
    (step : ∀ g, x*g ∈ I → (∀ a, a*f ∈ I → a*g ∈ I) → g ∈ I) : f ∈ I := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    rw [pow_succ',mul_assoc] at h
    apply step _ h
    intro a ha
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ ha

omit [IsDomain R] in
theorem remove_powers {x y z : R} (I : Ideal R) {i j k : ℕ}
    (h : ∀ f, x*f ∈ I → y*f ∈ I → z*f ∈ I → f ∈ I)
    (f : R) (hx : x^i*f ∈ I) (hy : y^j*f ∈ I) (hz : z^k*f ∈ I) : f ∈ I := by
  apply descend I f hx
  intro g hg hg'
  apply descend I g (hg' _ hy)
  intro w hw hw'
  apply descend I w (hw' _ (hg' _ hz))
  intro v hv hv'
  exact h _ (hv' _ (hw' _ hg)) (hv' _ hw) hv
