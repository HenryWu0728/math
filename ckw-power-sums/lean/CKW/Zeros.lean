module

public import CKW.Field
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
namespace CKW
variable {a b c : ℕ}

open MvPolynomial
abbrev Poly (k : Type*) [CommRing k] := MvPolynomial (Fin 3) k
def powerSum (k : Type*) [CommRing k] (n : ℕ) : Poly k := X 0 ^ n + X 1 ^ n + X 2 ^ n
def equations (k : Type*) [CommRing k] (a b c : ℕ) : Ideal (Poly k) :=
  Ideal.span {powerSum k a, powerSum k b, powerSum k c}

theorem projective_padic (h : Degrees a b c) (hd : 6 ∣ a*b*c) (x y z : PadicAlgCl 3)
    (ha : x^a+y^a+z^a=0) (hb : x^b+y^b+z^b=0) (hc : x^c+y^c+z^c=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have aux (x y z : PadicAlgCl 3)
      (ha : x^a+y^a+z^a=0) (hb : x^b+y^b+z^b=0) (hc : x^c+y^c+z^c=0) : z=0 := by
    by_contra hz
    have eq (n : ℕ) (e : x^n+y^n+z^n=0) : S (x/z) (y/z) n=0 := by
      rw [S,div_pow,div_pow];field_simp;linear_combination e
    exact padic h hd _ _ (eq _ ha) (eq _ hb) (eq _ hc)
  exact ⟨aux y z x (by linear_combination ha) (by linear_combination hb) (by linear_combination hc),
    aux x z y (by linear_combination ha) (by linear_combination hb) (by linear_combination hc),
    aux x y z ha hb hc⟩

theorem zero_set {K : Type*} [Field K] [Algebra ℚ K] (x : Fin 3 → K) :
    x ∈ zeroLocus K (equations ℚ a b c) ↔
    x 0^a+x 1^a+x 2^a=0 ∧ x 0^b+x 1^b+x 2^b=0 ∧ x 0^c+x 1^c+x 2^c=0 := by
  simp [equations,zeroLocus_span,powerSum]

theorem variable_power (h : Degrees a b c) (hd : 6 ∣ a*b*c) (i : Fin 3) :
    ∃ n : ℕ, (X i)^n ∈ equations ℚ a b c := by
  change X i ∈ (equations ℚ a b c).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K:=PadicAlgCl 3),mem_vanishingIdeal_iff]
  intro x hx
  obtain ⟨ha,hb,hc⟩ := (zero_set x).mp hx
  obtain ⟨h1,h2,h3⟩ := projective_padic h hd _ _ _ ha hb hc
  rw [aeval_X]
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

theorem complex_power (h : Degrees a b c) (hd : 6 ∣ a*b*c) (i : Fin 3) :
    ∃ n : ℕ, (X i)^n ∈ equations ℂ a b c := by
  obtain ⟨n,hn⟩ := variable_power h hd i
  have H := Ideal.mem_map_of_mem (MvPolynomial.map (σ:=Fin 3) (algebraMap ℚ ℂ)) hn
  exact ⟨n,by simpa [equations,Ideal.map_span,powerSum] using H⟩

theorem no_common_zero (ap : 0<a) (ab : a<b) (bc : b<c) (gcd : (a.gcd b).gcd c=1)
    (hd : 6 ∣ a*b*c) (x y z : ℂ)
    (ha : x^a+y^a+z^a=0) (hb : x^b+y^b+z^b=0) (hc : x^c+y^c+z^c=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  let u : Fin 3 → ℂ := ![x,y,z]
  have hu := (zero_set (a:=a) (b:=b) (c:=c) u).mpr ⟨ha,hb,hc⟩
  have aux (i : Fin 3) : u i=0 := by
    obtain ⟨n,hn⟩ := variable_power ⟨ap,ab,bc,gcd⟩ hd i
    have e := (mem_zeroLocus_iff.mp hu) _ hn
    rw [map_pow,aeval_X] at e
    exact eq_zero_of_pow_eq_zero e
  exact ⟨aux 0,aux 1,aux 2⟩
