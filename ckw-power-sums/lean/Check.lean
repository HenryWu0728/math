import SectionEight

/-!
Check the original statements with expanded power sums and independently defined valuation.
The new checks use the explicit residue test as their interface to Section 7.
All implicit parameters in the public theorems must be discharged by these inputs.
-/
open MvPolynomial

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℂ)
      [(X 0 ^ a + X 1 ^ a + X 2 ^ a : MvPolynomial (Fin 3) ℂ),
       X 0 ^ b + X 1 ^ b + X 2 ^ b,
       X 0 ^ c + X 1 ^ c + X 2 ^ c] ↔ 6 ∣ a * b * c :=
  CKW.ckw ha hab hbc hg

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) :
    (∀ x y z : ℂ, x^a + y^a + z^a = 0 → x^b + y^b + z^b = 0 →
       x^c + y^c + z^c = 0 → x = 0 ∧ y = 0 ∧ z = 0) ↔ 6 ∣ a * b * c :=
  CKW.ckw_zeros ha hab hbc hg

/-- info: 'CKW.ckw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.ckw

/-- info: 'CKW.ckw_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.ckw_zeros

#print CKW.powerSum
#check CKW.ckw
#check CKW.ckw_zeros
#print axioms CKW.ckw
#print axioms CKW.ckw_zeros

/- The two families are checked separately so their indices cannot silently change. -/
noncomputable section
namespace Specification

open scoped Classical

private def index (a : ℕ) := multiplicity 3 a
private def gap (a b : ℕ) :=
  if index a = index b then multiplicity 3 (b / 3^index b - a / 3^index a) else 0
private def spacing (a b c : ℕ) := max (gap a b) (max (gap a c) (gap b c))
private def val (x : PadicAlgCl 3) : WithTop ℝ :=
  if x = 0 then ⊤ else ↑(Real.log ‖x‖ / Real.log ‖(3 : PadicAlgCl 3)‖)
private def least (x y : PadicAlgCl 3) (a b c : ℕ) :=
  min (val (1+x^a+y^a)) (min (val (1+x^b+y^b)) (val (1+x^c+y^c)))
private def equality (a b c s : ℕ) (x y : PadicAlgCl 3) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1 ∧ 6 ∣ a*b*c ∧
  ¬(index a = index b ∧ index b = index c) ∧ spacing a b c = s ∧
  ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ least x y a b c = ↑(max (5/3 : ℝ) (1+(s:ℝ)))

example : val 3 = 1 := CKW.normal
example : val 0 = ⊤ := by simp [val]

example (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (mixed : ¬(index a = index b ∧ index b = index c))
    (x y : PadicAlgCl 3) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    least x y a b c ≤ ↑(max (5/3 : ℝ) (1+(spacing a b c : ℝ))) :=
  CKW.theorem_6_1.1 a b c ha hab hbc mixed x y hx hy

example (s : ℕ) : ∃ a b c x y, equality a b c s x y := CKW.theorem_6_1.2 s
example : ∃ x y, equality 3 8 33 0 x y ∧ 1+x^8+y^8=0 := CKW.Sharp.at_zero
example (s : ℕ) (hs : 0 < s) :
    ∃ x y, equality 1 6 (3*(2+3^s)) s x y ∧ 1+x^1+y^1=0 ∧ 1+x^6+y^6=0 :=
  CKW.Sharp.at_positive s hs


/- For Section 7, spell out the domain of the supremum and the competing
   levels. The digit test is checked separately against multiplicity. -/
open CKW.Profile in
example (m d e k r : ℕ) (hm : ¬3∣m) (hd : ¬3∣d) (he : ¬3∣e) (hk : 0<k) (hr : 0<r) :
    let V := {v | ∃ x y : PadicAlgCl 3, ‖x‖=1 ∧ ‖y‖=1 ∧
      least x y m (d*3^k) (e*3^(k+r)) = v}
    let C := insert (1 : WithTop ℝ) {v | ∃ (x y : F) (h : ℕ) (z : F),
      Entry m d e (k-1) r x y h z ∧ ↑(1+1/(3*(h:ℝ)) : ℝ) = v}
    {p : F × F | ∃ h z, Entry m d e (k-1) r p.1 p.2 h z}.Finite ∧ C.Finite ∧
      IsGreatest V (sSup V) ∧ IsGreatest C (sSup V) ∧
      sSup V ≤ ↑(1+1/(3*(3:ℝ)^r) : ℝ) :=
  CKW.theorem_7_1.1 m d e k r hm hd he hk hr

example (m j : ℕ) (hm : ¬3∣m) (hj : ¬3∣j) (ne : j ≠ m) :
    ∃ u : ℕ, (u=1 ∨ u=2) ∧ ¬3∣u ∧
      j ≡ m*(1+3^(index ((j-m)+(m-j)))*u) [MOD 3^(index ((j-m)+(m-j))+1)] :=
  CKW.Profile.digit_exists hm hj ne

example (k r : ℕ) (hk : 0<k) (hr : 0<r) :
    ∃ d e : ℕ, e = 3*3^r-1 ∧ d = 1+3^r*e ∧ ¬3∣d ∧ ¬3∣e ∧
      Nat.gcd (Nat.gcd 1 (d*3^k)) (e*3^(k+r)) = 1 ∧ 6 ∣ 1*(d*3^k)*(e*3^(k+r)) ∧
      index 1 = 0 ∧ index (d*3^k) = k ∧ index (e*3^(k+r)) = k+r ∧
      IsGreatest {v | ∃ x y : PadicAlgCl 3, ‖x‖=1 ∧ ‖y‖=1 ∧
        least x y 1 (d*3^k) (e*3^(k+r)) = v} ↑(1 + 1/(3*(3:ℝ)^r) : ℝ) :=
  CKW.theorem_7_1.2 k r hk hr

example : IsGreatest {v | ∃ x y : PadicAlgCl 3, ‖x‖=1 ∧ ‖y‖=1 ∧
    least x y 1 75 72 = v} ↑(10/9 : ℝ) := by
  obtain ⟨d,e,rfl,rfl,_,_,_,_,_,_,_,h⟩ := CKW.theorem_7_1.2 1 1 (by decide) (by decide)
  rw [show (10/9:ℝ) = 1+1/(3*3^1) by norm_num]
  exact h

private def pattern (m n p : ℕ) :=
  ∃ k r : ℕ, 0<k ∧ 0<r ∧ 3∣r ∧ index m = 0 ∧ index n = k ∧ index p = k+r

example (m n p : ℕ) (hm : 0<m) (mn : m<n) (np : n<p) (cop : (m.gcd n).gcd p=1)
    (om : Odd m) (on' : Odd n) (op : Odd p) (h3 : 3∣m*n*p) :
    ((∃ x y z : ℂ, x≠0 ∧ y≠0 ∧ z≠0 ∧
        x^m+y^m+z^m=0 ∧ x^n+y^n+z^n=0 ∧ x^p+y^p+z^p=0) → pattern m n p) ∧
    (¬ pattern m n p → ∀ x y z : ℂ, x≠0 ∨ y≠0 ∨ z≠0 →
      ((x^m+y^m+z^m=0 ∧ x^n+y^n+z^n=0 ∧ x^p+y^p+z^p=0) ↔
        ((x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0)))) :=
  CKW.theorem_8_1 hm mn np cop om on' op h3

open CKW.Profile in
example (a b c : ℕ) (ha : 0<a) (ab : a<b) (bc : b<c) (cop : (a.gcd b).gcd c=1)
    (h3 : ¬3∣a*b*c) (x y : O) (hx : ‖(x : PadicAlgCl 3)‖₊=1)
    (hy : ‖(y : PadicAlgCl 3)‖₊=1)
    (ea : 1+x^a+y^a=0) (eb : 1+x^b+y^b=0) (ec : 1+x^c+y^c=0)
    (hs : (rd x^a,rd y^a)=(rd x^b,rd y^b) ∨ (rd x^a,rd y^a)=(rd x^c,rd y^c) ∨
      (rd x^b,rd y^b)=(rd x^c,rd y^c)) :
    x^3=1 ∧ x≠1 ∧ y=x^2 ∧ y^3=1 ∧ y≠1 ∧ x≠y :=
  CKW.proposition_8_3 ha ab bc cop h3 ((rd_ne x).mpr hx) ((rd_ne y).mpr hy) ea eb ec hs

end Specification
end

#check CKW.theorem_6_1

/-- info: 'CKW.theorem_6_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.theorem_6_1
#print axioms CKW.theorem_6_1

/-- info: 'CKW.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.bound
#print axioms CKW.bound

/-- info: 'CKW.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.sharpness
#print axioms CKW.sharpness

/-- info: 'CKW.Sharp.at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.Sharp.at_zero
#print axioms CKW.Sharp.at_zero

/-- info: 'CKW.Sharp.at_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.Sharp.at_positive
#print axioms CKW.Sharp.at_positive

/-- info: 'CKW.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.normal
#print axioms CKW.normal

/-- info: 'CKW.theorem_7_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.theorem_7_1
#print axioms CKW.theorem_7_1

/-- info: 'CKW.Profile.finite_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.Profile.finite_test
#print axioms CKW.Profile.finite_test

/-- info: 'CKW.Profile.max_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.Profile.max_upper
#print axioms CKW.Profile.max_upper

/-- info: 'CKW.Profile.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.Profile.realize
#print axioms CKW.Profile.realize

/-- info: 'CKW.profile_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.profile_sharpness
#print axioms CKW.profile_sharpness

/-- info: 'CKW.theorem_8_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.theorem_8_1
#print axioms CKW.theorem_8_1

/-- info: 'CKW.odd_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.odd_classification
#print axioms CKW.odd_classification

/-- info: 'CKW.proposition_8_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.proposition_8_3
#print axioms CKW.proposition_8_3

/-- info: 'CKW.units_cyclotomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CKW.units_cyclotomic
#print axioms CKW.units_cyclotomic
