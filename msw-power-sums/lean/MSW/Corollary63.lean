module

public import MSW.Positive
public import MSW.ResidueTangent
public import CKW.Theorem12
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

/-!
# Corollary 6.3. Lifting common zeros at three

The first two equations force both coordinates to be algebraic over ℚ.
We transfer them together to ℂ before applying the projective classification.
-/

noncomputable section
namespace MSW

variable {a b c : ℕ}
section Transfer
variable {K : Type*} [Field K] [CharZero K] {x y : K}

open Polynomial in
/-- The two smaller degrees already suffice for algebraicity. The coefficient
of degree a is a signed copy of b, including when a and b have different parity. -/
theorem algebraic_of_two_zeros (ha : 0 < a) (ab : a < b)
    (za : S x y a = 0) (zb : S x y b = 0) : IsAlgebraic ℚ x := by
  let f (i j : ℕ) := expand ℚ i ((-(1+X))^j)
  have ca : (f a b).coeff a ≠ 0 := by
    have e := coeff_expand_mul ha ((-(1+X):ℚ[X])^b) 1
    rw [one_mul] at e
    rw [show f a b = _ from rfl,e,neg_pow,show (-1:ℚ[X])^b = C ((-1:ℚ)^b) by simp,
      coeff_C_mul,coeff_one_add_X_pow,Nat.choose_one_right]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (ha.trans ab).ne')
  have cb : (f b a).coeff a = 0 := by
    rw [show f b a = _ from rfl,coeff_expand (ha.trans ab),
      ite_eq_right (Nat.not_dvd_of_pos_of_lt ha ab)]
  refine ⟨f a b - f b a,sub_ne_zero.mpr (fun e ↦ ca (e ▸ cb)),?_⟩
  have ev (i j : ℕ) : aeval x (f i j) = (-(1+x^i))^j := by simp [f]
  unfold S at za zb
  rw [map_sub,ev,ev,show -(1+x^a) = y^a by linear_combination -za,
    show -(1+x^b) = y^b by linear_combination -zb,pow_right_comm,sub_self]

/-- With all three projective coordinates nonzero, the normalized pair
in any characteristic-zero field consists of the two primitive cube roots. -/
theorem cyclotomic_of_point (d : CKW.Degrees a b c) (p : Point a b c x y) :
    x^3 = 1 ∧ x ≠ 1 ∧ y = x^2 ∧ y^3 = 1 ∧ y ≠ 1 ∧ x ≠ y := by
  let E := algebraicClosure ℚ K
  let X : E := ⟨x,mem_algebraicClosure_iff.mpr (algebraic_of_two_zeros d.ap d.ab p.za p.zb)⟩
  let Y : E := ⟨y,mem_algebraicClosure_iff.mpr (algebraic_of_two_zeros (y:=x) d.ap d.ab
    (by simpa only [S,add_right_comm] using p.za) (by simpa only [S,add_right_comm] using p.zb))⟩
  let f : E →+* ℂ := (IsAlgClosed.lift (R:=ℚ)).toRingHom
  have nx : f X ≠ 0 := (map_ne_zero_iff f f.injective).mpr (fun e ↦ p.hx (congrArg E.val e))
  have ny : f Y ≠ 0 := (map_ne_zero_iff f f.injective).mpr (fun e ↦ p.hy (congrArg E.val e))
  have tr (j : ℕ) (z : S x y j = 0) : (f X)^j + (f Y)^j + 1^j = 0 := by
    have e : S X Y j = 0 := Subtype.ext z
    rw [one_pow,← add_rotate]
    simpa only [S,map_add,map_pow,map_one,map_zero,add_assoc] using congrArg f e
  rcases (classification d.ap d.ab d.bc d.gcd (f X) (f Y) 1 (.inl nx)).mp
      ⟨tr a p.za,tr b p.zb,tr c p.zc⟩ with ⟨_,bd⟩|⟨_,w,cw,nw,ex,ey⟩
  · simp [nx,ny] at bd
  rw [one_mul] at ex ey
  have cx : X^3 = 1 := f.injective (by rw [map_pow,ex,cw,map_one])
  have e : Y = X^2 := f.injective (by rw [map_pow,ex,ey])
  have n : X ≠ 1 := fun h ↦ nw (by rw [← ex,h,map_one])
  have cx' : x^3 = 1 := congrArg E.val cx
  have e' : y = x^2 := congrArg E.val e
  have n' : x ≠ 1 := fun h ↦ n (Subtype.ext h)
  subst y
  refine ⟨cx',n',rfl,by rw [pow_right_comm,cx',one_pow],?_,?_⟩
  · intro h; exact n' (by linear_combination cx' - x*h)
  · intro h; exact n' (by linear_combination cx' + (x+1)*h)

end Transfer

open CKW (K₃ v3)
open CKW.Profile (O F rd)

/-- Corollary 6.3(i). No condition on the residue of u or on divisibility
of the degrees by three is needed. -/
theorem corollary_6_3_i (ha : 0 < a) (ab : a < b) (bc : b < c) (hg : (a.gcd b).gcd c = 1)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) :
    ¬ ∃ x u : K₃, x ≠ 0 ∧ 0 < v3 x ∧
      u^a = 1+x^a ∧ u^b = 1+x^b ∧ u^c = 1+x^c := by
  rintro ⟨x,u,hx,vx,ea,eb,ec⟩
  have bad (j : ℕ) (hj : 0 < j) (h : ‖x^j‖ = 1) : False := by
    rw [norm_pow] at h
    have n : ‖x‖ = 1 := (pow_left_inj₀ (norm_nonneg x) zero_le_one hj.ne').mp
      (h.trans (one_pow j).symm)
    exact vx.ne' ((CKW.v3_zero_iff x).mpr n)
  have hu : u ≠ 0 := by
    intro e
    rw [e,zero_pow ha.ne'] at ea
    exact bad a ha (by rw [show x^a = -1 by linear_combination -ea,norm_neg,norm_one])
  have eq (j : ℕ) (odd : Odd j) (e : u^j = 1+x^j) : S x (-u) j = 0 := by
    rw [S,odd.neg_pow,e,add_neg_cancel]
  have p : Point a b c x (-u) := ⟨hx,neg_ne_zero.mpr hu,eq _ oa ea,eq _ ob eb,eq _ oc ec⟩
  exact bad 3 (by decide) (by rw [(cyclotomic_of_point ⟨ha,ab,bc,hg⟩ p).1,norm_one])

/-- All cube roots of unity reduce to one in characteristic three. -/
private theorem residue_cube {u : O} (hu : u^3 = 1) : rd u = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n:=3)
  rw [sub_pow_char,← map_pow,hu,map_one,one_pow,sub_self]

/-- Corollary 6.3(ii). The residue point and the common affine tangent line
are explicit. The two elements of O are units in the algebraic closure of ℚ₃. -/
theorem corollary_6_3_ii (ha : 0 < a) (ab : a < b) (bc : b < c) (hg : (a.gcd b).gcd c = 1)
    (h3 : ¬3 ∣ a*b*c) :
    ∀ x y : O, IsUnit x → IsUnit y → S x y a = 0 → S x y b = 0 → S x y c = 0 →
      x^3 = 1 ∧ x ≠ 1 ∧ y = x^2 ∧ y^3 = 1 ∧ y ≠ 1 ∧ x ≠ y ∧
      rd x = 1 ∧ rd y = 1 ∧
      ∀ j : ℕ, (j = a ∨ j = b ∨ j = c) →
        tangent j (rd x) (rd y) = {p : F × F | p.1 + p.2 = 2} := by
  intro x y hx hy za zb zc
  have tr (j : ℕ) (h : S x y j = 0) : S (O.subtype x) (O.subtype y) j = 0 := by
    simpa [S] using congrArg O.subtype h
  have p : Point a b c (O.subtype x) (O.subtype y) :=
    ⟨(hx.map O.subtype).ne_zero,(hy.map O.subtype).ne_zero,tr _ za,tr _ zb,tr _ zc⟩
  obtain ⟨cx,nx,e,cy,ny,ne⟩ := cyclotomic_of_point ⟨ha,ab,bc,hg⟩ p
  have rx : rd x = 1 := residue_cube (Subtype.ext cx)
  have ry : rd y = 1 := residue_cube (Subtype.ext cy)
  refine ⟨Subtype.ext cx,fun h ↦ nx (congrArg O.subtype h),Subtype.ext e,Subtype.ext cy,
    fun h ↦ ny (congrArg O.subtype h),fun h ↦ ne (congrArg O.subtype h),rx,ry,?_⟩
  intro j hj
  rw [rx,ry]
  apply tangent_one
  rw [Nat.prime_three.dvd_mul,Nat.prime_three.dvd_mul] at h3
  rcases hj with rfl|rfl|rfl <;> tauto

/-- The two answers to Questions 8.2 and 8.4 of the CKW paper. -/
theorem corollary_6_3 (ha : 0 < a) (ab : a < b) (bc : b < c) (hg : (a.gcd b).gcd c = 1) :
    (Odd a → Odd b → Odd c →
      ¬ ∃ x u : K₃, x ≠ 0 ∧ 0 < v3 x ∧
        u^a = 1+x^a ∧ u^b = 1+x^b ∧ u^c = 1+x^c) ∧
    (¬3 ∣ a*b*c →
      ∀ x y : O, IsUnit x → IsUnit y → S x y a = 0 → S x y b = 0 → S x y c = 0 →
        x^3 = 1 ∧ x ≠ 1 ∧ y = x^2 ∧ y^3 = 1 ∧ y ≠ 1 ∧ x ≠ y ∧
        rd x = 1 ∧ rd y = 1 ∧
        ∀ j : ℕ, (j = a ∨ j = b ∨ j = c) →
          tangent j (rd x) (rd y) = {p : F × F | p.1 + p.2 = 2}) :=
  ⟨corollary_6_3_i ha ab bc hg,corollary_6_3_ii ha ab bc hg⟩

/-- In particular a residue point with three pairwise distinct tangents cannot
lift to a common unit zero. The equality of even the first two lines suffices. -/
theorem no_distinct_tangent_lift (ha : 0 < a) (ab : a < b) (bc : b < c) (hg : (a.gcd b).gcd c = 1)
    (h3 : ¬3 ∣ a*b*c) (ξ η : F)
    (distinct : tangent a ξ η ≠ tangent b ξ η ∧ tangent a ξ η ≠ tangent c ξ η ∧
      tangent b ξ η ≠ tangent c ξ η) :
    ¬ ∃ x y : O, IsUnit x ∧ IsUnit y ∧ rd x = ξ ∧ rd y = η ∧
      S x y a = 0 ∧ S x y b = 0 ∧ S x y c = 0 := by
  rintro ⟨x,y,hx,hy,rfl,rfl,za,zb,zc⟩
  obtain ⟨_,_,_,_,_,_,_,_,line⟩ := (corollary_6_3 ha ab bc hg).2 h3 x y hx hy za zb zc
  exact distinct.1 ((line a (.inl rfl)).trans (line b (.inr (.inl rfl))).symm)

end MSW
