module

public import CKW
public import MSW

@[expose] public section

/-!
# Common zeros in Section 8

The later proof of the Melánová–Sturmfels–Winter classification implies the
two results of Section 8 in stronger forms. The odd case has no exceptional
valuation pattern. In the case of degrees prime to three we transfer two
polynomial identities from ℂ by the Nullstellensatz over ℚ, so the conclusion
holds even without a coincidence among the residue pairs.
-/

noncomputable section
namespace CKW
variable {m n p a b c : ℕ}

/-- The three projective boundary points are all the common zeros even
when the valuation pattern of Theorem 8.1 holds. -/
theorem odd_classification (hm : 0 < m) (mn : m < n) (np : n < p)
    (cop : (m.gcd n).gcd p = 1) (om : Odd m) (on' : Odd n) (op : Odd p)
    (h3 : 3 ∣ m*n*p) (x y z : ℂ) (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (x^m+y^m+z^m=0 ∧ x^n+y^n+z^n=0 ∧ x^p+y^p+z^p=0) ↔
    ((x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0)) := by
  have h2 : ¬ 2 ∣ m*n*p := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact (om.mul on').mul op
  rw [MSW.classification hm mn np cop x y z nz]
  simp [h2,h3]

/-- Theorem 8.1. The implication for points with three nonzero coordinates
is vacuous by the stronger classification, which also gives the converse
for boundary points. -/
theorem theorem_8_1 (hm : 0 < m) (mn : m < n) (np : n < p)
    (cop : (m.gcd n).gcd p = 1) (om : Odd m) (on' : Odd n) (op : Odd p)
    (h3 : 3 ∣ m*n*p) :
    ((∃ x y z : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
        x^m+y^m+z^m=0 ∧ x^n+y^n+z^n=0 ∧ x^p+y^p+z^p=0) →
      ∃ k r : ℕ, 0 < k ∧ 0 < r ∧ 3 ∣ r ∧
        vIndex m = 0 ∧ vIndex n = k ∧ vIndex p = k+r) ∧
    ((¬ ∃ k r : ℕ, 0 < k ∧ 0 < r ∧ 3 ∣ r ∧
        vIndex m = 0 ∧ vIndex n = k ∧ vIndex p = k+r) →
      ∀ x y z : ℂ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
        ((x^m+y^m+z^m=0 ∧ x^n+y^n+z^n=0 ∧ x^p+y^p+z^p=0) ↔
         ((x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0)))) := by
  have h := odd_classification hm mn np cop om on' op h3
  refine ⟨?_,fun _ ↦ h⟩
  rintro ⟨x,y,z,hx,hy,hz,hs⟩
  rcases (h x y z (.inl hx)).mp hs with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · exact (hx e).elim
  · exact (hy e).elim
  · exact (hz e).elim

open MvPolynomial
variable {K : Type*} [Field K] [CharZero K]

/-- A rational polynomial vanishing on the cyclotomic points vanishes
on every common zero with three nonzero coordinates in characteristic zero.
Multiplication by the coordinate product includes the boundary in the
vanishing locus before applying the Nullstellensatz. -/
private theorem transfer_cyclotomic (d : Degrees a b c) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : S x y a = 0) (hb : S x y b = 0) (hc : S x y c = 0)
    (f : Poly ℚ) (hf : ∀ z ω : ℂ, ω^3 = 1 → ω ≠ 1 → aeval ![z*ω,z*ω^2,z] f = 0) :
    aeval ![x,y,1] f = 0 := by
  have hr : X 0 * X 1 * X 2 * f ∈ (equations ℚ a b c).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ),mem_vanishingIdeal_iff]
    intro w hw
    simp only [map_mul,aeval_X]
    by_cases h : w 0 = 0
    · simp [h]
    rcases (MSW.classification d.ap d.ab d.bc d.gcd (w 0) (w 1) (w 2) (.inl h)).mp
        ((zero_set w).mp hw) with ⟨_,h'⟩|⟨_,ω,hω,nω,e₀,e₁⟩
    · rcases h' with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> simp [e]
    · have ew : w = ![w 2*ω,w 2*ω^2,w 2] := by
        funext i
        fin_cases i
        · exact e₀
        · exact e₁
        · rfl
      exact mul_eq_zero_of_right _ (by rw [ew];exact hf _ _ hω nω)
  let w : Fin 3 → K := ![x,y,1]
  have fix (j : ℕ) (h : S x y j = 0) : w 0^j+w 1^j+w 2^j = 0 := by
    change x^j+y^j+1^j=0
    rw [one_pow]
    unfold S at h
    linear_combination h
  have hw := (zero_set (a:=a) (b:=b) (c:=c) w).mpr ⟨fix _ ha,fix _ hb,fix _ hc⟩
  have e := mem_vanishingIdeal_iff.mp
    (radical_le_vanishingIdeal_zeroLocus (K:=K) (equations ℚ a b c) hr) w hw
  simpa [w,hx,hy] using e

/-- A full-support common zero in any field of characteristic zero
is cyclotomic. No congruence of residue pairs is needed. -/
theorem units_cyclotomic (ap : 0 < a) (ab : a < b) (bc : b < c)
    (cop : (a.gcd b).gcd c = 1) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : S x y a = 0) (hb : S x y b = 0) (hc : S x y c = 0) :
    x^3 = 1 ∧ x ≠ 1 ∧ y = x^2 ∧ y^3 = 1 ∧ y ≠ 1 ∧ x ≠ y := by
  have tr := transfer_cyclotomic ⟨ap,ab,bc,cop⟩ hx hy ha hb hc
  have quad : x^2 + x + 1 = 0 := by
    have e := tr (X 0^2 + X 0*X 2 + X 2^2) (by
      intro z ω hω nω
      have q := (mul_eq_zero.mp (show (ω-1)*(ω^2+ω+1)=0 by
        linear_combination hω)).resolve_left (sub_ne_zero.mpr nω)
      simp
      linear_combination z^2*q)
    simpa using e
  have pair : y = x^2 := by
    have e := tr (X 1*X 2 - X 0^2) (by
      intro z ω _ _
      simp
      ring)
    simpa [sub_eq_zero] using e
  have cube : x^3 = 1 := by linear_combination (x-1)*quad
  have nx : x ≠ 1 := by intro e; rw [e] at quad; norm_num at quad
  subst y
  refine ⟨cube,nx,rfl,by rw [pow_right_comm,cube,one_pow],?_,?_⟩
  · intro e
    exact nx (by linear_combination cube - x*e)
  · intro e
    exact nx (by linear_combination cube + (x+1)*e)

open Profile

/-- Proposition 8.3 for units in the valuation ring of the algebraic
closure of ℚ₃. The two residue pairs may coincide at any of the three
choices of two degrees. -/
theorem proposition_8_3 (ap : 0 < a) (ab : a < b) (bc : b < c)
    (cop : (a.gcd b).gcd c = 1) (_h3 : ¬ 3 ∣ a*b*c)
    {x y : O} (hx : rd x ≠ 0) (hy : rd y ≠ 0)
    (ha : S x y a = 0) (hb : S x y b = 0) (hc : S x y c = 0)
    (_same : (rd x^a,rd y^a) = (rd x^b,rd y^b) ∨
             (rd x^a,rd y^a) = (rd x^c,rd y^c) ∨
             (rd x^b,rd y^b) = (rd x^c,rd y^c)) :
    x^3 = 1 ∧ x ≠ 1 ∧ y = x^2 ∧ y^3 = 1 ∧ y ≠ 1 ∧ x ≠ y := by
  have nz {t : O} (ht : rd t ≠ 0) : O.subtype t ≠ 0 := by
    intro e
    have h : t = 0 := Subtype.ext e
    exact ht (h ▸ map_zero rd)
  have eq (j : ℕ) (h : S x y j = 0) : S (O.subtype x) (O.subtype y) j = 0 := by
    simpa [S] using congrArg O.subtype h
  obtain ⟨cx,nx,pair,cy,ny,ne⟩ :=
    units_cyclotomic ap ab bc cop (nz hx) (nz hy) (eq _ ha) (eq _ hb) (eq _ hc)
  exact ⟨Subtype.ext cx,fun h ↦ nx (congrArg O.subtype h),Subtype.ext pair,Subtype.ext cy,
    fun h ↦ ny (congrArg O.subtype h),fun h ↦ ne (congrArg O.subtype h)⟩

end CKW
