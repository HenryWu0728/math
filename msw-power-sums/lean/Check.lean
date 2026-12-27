import MSW

/-!
An independent specification, expanded entirely in ordinary complex arithmetic.
The two displayed alternatives use the representatives [1 : ω : ω²] and
[1 : ω² : ω]. Normalizing at z instead of x simply cycles their coordinates.
-/

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (ω : ℂ) (hω : ω^3 = 1) (nw : ω ≠ 1)
    (x y z : ℂ) (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (x^a + y^a + z^a = 0 ∧ x^b + y^b + z^b = 0 ∧ x^c + y^c + z^c = 0) ↔
    (¬ 2 ∣ a*b*c ∧ ((x = 0 ∧ y+z = 0) ∨ (y = 0 ∧ x+z = 0) ∨ (z = 0 ∧ x+y = 0))) ∨
    (¬ 3 ∣ a*b*c ∧ ((x = z*ω ∧ y = z*ω^2) ∨ (x = z*ω^2 ∧ y = z*ω))) :=
  MSW.conjecture12 ha hab hbc hg ω hω nw x y z nz

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (x y z : ℂ) (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (x^a + y^a + z^a = 0 ∧ x^b + y^b + z^b = 0 ∧ x^c + y^c + z^c = 0) ↔
    (¬ 2 ∣ a*b*c ∧ ((x = 0 ∧ y+z = 0) ∨ (y = 0 ∧ x+z = 0) ∨ (z = 0 ∧ x+y = 0))) ∨
    (¬ 3 ∣ a*b*c ∧ ∃ ω : ℂ, ω^3 = 1 ∧ ω ≠ 1 ∧ x = z*ω ∧ y = z*ω^2) :=
  MSW.classification ha hab hbc hg x y z nz

/-- info: 'MSW.conjecture12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.conjecture12

/-- info: 'MSW.classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.classification

/-! The signed specification uses mathlib's finite-order predicate. The
extended cardinal of an infinite set is greater than every natural number. -/

example (X Y Z : ℂ) (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (nt : ¬ IsOfFinOrder (X/Y) ∨ ¬ IsOfFinOrder (Y/Z) ∨ ¬ IsOfFinOrder (X/Z)) :
    {j : ℤ | X^j + Y^j + Z^j = 0}.encard ≤ 2 := by
  simp only [isOfFinOrder_iff_pow_eq_one] at nt
  exact MSW.theorem_1_2 hX hY hZ nt

example : ∃ X Y Z : ℂ, X ≠ 0 ∧ Y ≠ 0 ∧ Z ≠ 0 ∧ X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
    X^3 + X - 1 = 0 ∧ Y^3 + Y - 1 = 0 ∧ Z^3 + Z - 1 = 0 ∧
    (¬ IsOfFinOrder (X/Y) ∨ ¬ IsOfFinOrder (Y/Z) ∨ ¬ IsOfFinOrder (X/Z)) ∧
    {j : ℤ | X^j + Y^j + Z^j = 0} = {1,11} ∧
    {j : ℤ | X^j + Y^j + Z^j = 0}.encard = 2 := by
  simp only [isOfFinOrder_iff_pow_eq_one]
  exact MSW.sharpness

/-- info: 'MSW.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.theorem_1_2

/-- info: 'MSW.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.sharpness

/-! Verify the generic assertions independently of the project notation.
The exceptional set is contained in D = 0 for a nonzero polynomial D. -/
open MvPolynomial

example (a b c : ℕ) (ha : 0<a) (ab : a<b) (bc : b<c) (hg : (a.gcd b).gcd c=1) :
    ∃ D : MvPolynomial (Fin 3) ℂ, D ≠ 0 ∧ ∀ y : Fin 3 → ℂ, eval y D ≠ 0 →
    let μ := if 3 ∣ a*b*c then 0 else
      if a%3=b%3 ∧ b%3=c%3 then 2*a else if b%3=c%3 then min b (2*a) else a
    {p : ℂ × ℂ × ℂ | p.1^a + p.2.1^a + p.2.2^a = y 0 ∧
      p.1^b + p.2.1^b + p.2.2^b = y 1 ∧
      p.1^c + p.2.1^c + p.2.2^c = y 2}.encard =
      ↑(a*b*c - (if 2 ∣ a*b*c then 0 else 3*a*b) - 2*μ) :=
  MSW.theorem_7_1 ha ab bc hg

example (a b c : ℕ) (ha : 0<a) (ab : a<b) (bc : b<c) (hg : (a.gcd b).gcd c=1) :
    ∃ D : MvPolynomial (Fin 3) ℂ, D ≠ 0 ∧ ∀ y : Fin 3 → ℂ, eval y D ≠ 0 →
    let F : ℕ → ℂ → MvPolynomial (Fin 4) ℂ :=
      fun j d => X 0 ^ j + X 1 ^ j + X 2 ^ j - C d * X 3 ^ j
    let I := Ideal.span {F a (y 0),F b (y 1),F c (y 2)}
    let j := if 3 ∣ a*b*c then 0 else
      if a%3=b%3 ∧ b%3=c%3 then a else if b%3=c%3 then min b (2*a) else a
    ∃ J : Ideal (MvPolynomial (Fin 4) ℂ),
      (∀ p, p ∈ J ↔ ∃ n : ℕ, p * (X 0 * X 1 * X 2)^n ∈ I) ∧
      IsLeast {k : ℕ | J.colon {(X 3)^k} = J.colon {(X 3)^(k+1)}} j ∧
      IsLeast {k : ℕ | I.colon {(X 3)^k} = I.colon {(X 3)^(k+1)}}
        (if 2 ∣ a*b*c then j else a+b-a.gcd b) := by
  obtain ⟨D,n,h⟩ := MSW.theorem_7_2 ha ab bc hg
  exact ⟨D,n,fun y hy => ⟨MSW.torusIdeal a b c (y 0) (y 1) (y 2),
    fun _ => MSW.mem_saturate,h y hy⟩⟩

-- With two distinct nonzero residues, recover min(d,2s) in every
-- position of the singleton residue s.
example (a b c : ℕ) (ab : a<b) (bc : b<c) (h : ¬ 3 ∣ a*b*c)
    (mixed : ¬ (a%3=b%3 ∧ b%3=c%3)) :
    MSW.mu a b c = (if b%3=c%3 then min b (2*a) else
      if a%3=c%3 then min a (2*b) else min a (2*c)) ∧
    MSW.cubeIndex a b c = MSW.mu a b c := by
  simp only [MSW.mu,MSW.cubeIndex,h,mixed,ite_false,
    min_eq_left (show a ≤ 2*b by omega), min_eq_left (show a ≤ 2*c by omega),
    ite_self,and_self]

-- The two indices at (1,5,7) are distinct on the very same open set.
example : MSW.Generically fun A B C =>
    (MSW.fiber 1 5 7 A B C).ncard = 18 ∧
    IsLeast {k | MSW.stable (MSW.torusIdeal 1 5 7 A B C) k} 1 ∧
    IsLeast {k | MSW.stable (MSW.homogeneousIdeal 1 5 7 A B C) k} 5 := by
  refine (MSW.recovery (a:=1) (b:=5) (c:=7) (by decide) (by decide)
    (by decide) (by decide)).mono ?_
  rintro A B C ⟨_,e,hs,hi⟩
  refine ⟨?_,MSW.least_stable hs,MSW.least_stable hi⟩
  change 35 = (MSW.fiber 1 5 7 A B C).ncard + 15 + 2 * 1 at e
  omega

/-- info: 'MSW.recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.recovery

/-- info: 'MSW.theorem_7_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.theorem_7_1

/-- info: 'MSW.theorem_7_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MSW.theorem_7_2
