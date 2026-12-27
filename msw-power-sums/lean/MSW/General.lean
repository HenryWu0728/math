module

public import MSW.Chart
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace MSW
open MvPolynomial

/-- A property holds on a nonempty principal Zariski open subset of the target. -/
def Generically (P : ℂ → ℂ → ℂ → Prop) : Prop :=
  ∃ D : MvPolynomial (Fin 3) ℂ, D ≠ 0 ∧
    ∀ y : Fin 3 → ℂ, eval y D ≠ 0 → P (y 0) (y 1) (y 2)

namespace Generically
variable {P Q : ℂ → ℂ → ℂ → Prop}

theorem exists_point (h : Generically P) : ∃ A B C, P A B C := by
  obtain ⟨D,n,h⟩ := h
  by_contra! bad
  exact n (MvPolynomial.funext fun y => by
    rw [map_zero]
    exact of_not_not fun hy => bad _ _ _ (h y hy))

theorem mono (h : Generically P) (f : ∀ A B C, P A B C → Q A B C) :
    Generically Q := by
  obtain ⟨D,n,h⟩ := h
  exact ⟨D,n,fun y hy => f _ _ _ (h y hy)⟩

theorem and (h : Generically P) (g : Generically Q) :
    Generically (fun A B C => P A B C ∧ Q A B C) := by
  obtain ⟨D,n,h⟩ := h
  obtain ⟨E,m,g⟩ := g
  refine ⟨D*E,mul_ne_zero n m,fun y hy => ?_⟩
  rw [map_mul] at hy
  exact ⟨h y (left_ne_zero_of_mul hy), g y (right_ne_zero_of_mul hy)⟩

end Generically

namespace Recovery

abbrev P3 := MvPolynomial (Fin 3) ℂ
abbrev P4 := MvPolynomial (Fin 4) ℂ

/-- The projection of a hypersurface under any polynomial self-map is
contained in a hypersurface. Algebraic dependence of the coordinates
already suffices if the map is not dominant. -/
theorem avoid (p : Fin 3 → P3) {d : P3} (hd : d ≠ 0) :
    ∃ D : P3, D ≠ 0 ∧ d ∣ aeval p D := by
  by_cases hi : AlgebraicIndependent ℂ p
  · have ht := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp)
    obtain ⟨r,n,rh⟩ := (ht.isAlgebraic.isAlgebraic d).exists_ne_zero_dvd
      (mem_nonZeroDivisors_of_ne_zero hd)
    have mem : r.val ∈ (aeval (R:=ℂ) p).range :=
      (Algebra.adjoin_range_eq_range_aeval ℂ p).le r.property
    obtain ⟨D,e⟩ := mem
    change aeval (R:=ℂ) p D = r.val at e
    refine ⟨D,fun z => n (Subtype.ext ?_),by rw [e]; exact rh⟩
    rw [← e,z,map_zero]
    rfl
  · rw [algebraicIndependent_iff] at hi
    push Not at hi
    obtain ⟨D,e,n⟩ := hi
    exact ⟨D,n,e.symm ▸ dvd_zero d⟩

def alt {R : Type} [CommRing R] (u v w p q r l m n : R) : R :=
  u*(q*n-r*m) + v*(r*l-p*n) + w*(p*m-q*l)

def jac {R : Type} [CommRing R] (a b c : ℕ) (x y z : R) : R :=
  alt (x^(a-1)) (y^(a-1)) (z^(a-1))
    (x^(b-1)) (y^(b-1)) (z^(b-1))
    (x^(c-1)) (y^(c-1)) (z^(c-1))

structure General (a b c : ℕ) (A B C : ℂ) : Prop where
  hA : A ≠ 0
  hB : B ≠ 0
  hAB : A^(b/a.gcd b) ≠ B^(a/a.gcd b)
  hgen : 2*a=b → B / (b:ℂ) ≠ ((b:ℂ)-c) / 6 * (A / (a:ℂ))^2
  simple : ∀ x y z : ℂ, x^a+y^a+z^a=A → x^b+y^b+z^b=B → x^c+y^c+z^c=C →
    x+2*y+3*z ≠ 0 ∧ jac a b c x y z ≠ 0

private theorem alt_test (a b c : ℕ) (ha : 0<a) (hab : a<b) (hbc : b<c) :
    jac a b c (1:ℂ) 2 4 ≠ 0 := by
  have h (i j : ℕ) (h : i<j) : (2:ℂ)^j - 2^i ≠ 0 := by
    have hh : (2:ℝ)^i < 2^j := pow_right_strictMono₀ (show (1:ℝ)<2 by norm_num) h
    exact sub_ne_zero.mpr (by exact_mod_cast hh.ne')
  have e (i : ℕ) : (4:ℂ)^i = ((2:ℂ)^i)^2 := by
    rw [pow_right_comm]
    norm_num
  simp only [jac,alt,one_pow,e]
  convert mul_ne_zero (mul_ne_zero (h (a-1) (b-1) (by omega))
    (h (a-1) (c-1) (by omega))) (h (b-1) (c-1) (by omega)) using 2
  ring

private theorem simple_general {a b c : ℕ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    Generically fun A B C => ∀ x y z : ℂ,
      x^a+y^a+z^a=A → x^b+y^b+z^b=B → x^c+y^c+z^c=C →
      x+2*y+3*z ≠ 0 ∧ jac a b c x y z ≠ 0 := by
  let f (j : ℕ) : P3 := X 0 ^ j + X 1 ^ j + X 2 ^ j
  let p : Fin 3 → P3 := ![f a,f b,f c]
  let d : P3 := (X 0 + 2*X 1 + 3*X 2) * jac a b c (X 0) (X 1) (X 2)
  have test (x y z : ℂ) :
      aeval ![x,y,z] d = (x+2*y+3*z) * jac a b c x y z := by
    simp [d,jac,alt]
  have nd : d ≠ 0 := by
    intro e
    have hh := test 1 2 4
    rw [e,map_zero] at hh
    exact (mul_ne_zero (by norm_num : (1:ℂ)+2*2+3*4≠0) (alt_test a b c ha hab hbc)) hh.symm
  obtain ⟨D,n,q,hq⟩ := avoid p nd
  refine ⟨D,n,fun Y h x y z ea eb ec => ?_⟩
  have hp : (fun i => aeval (R:=ℂ) ![x,y,z] (p i)) = Y := by
    funext i
    fin_cases i <;> simp [p,f,ea,eb,ec]
  have hv := congrArg (aeval (R:=ℂ) ![x,y,z]) hq
  rw [comp_aeval_apply,hp,aeval_eq_eval,map_mul,test] at hv
  rw [hv] at h
  exact mul_ne_zero_iff.mp (left_ne_zero_of_mul h)

theorem general {a b c : ℕ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    Generically (General a b c) := by
  let g := a.gcd b
  have hn : a/g ≠ 0 := (Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)).ne'
  let E : P3 := X 0 ^ (b/g) - X 1 ^ (a/g)
  have he : E ≠ 0 := by
    intro h
    have h' := congrArg (eval ![(1:ℂ),0,0]) h
    simp [E,hn] at h'
  let F : P3 := X 1 * C (b:ℂ)⁻¹ - C (((b:ℂ)-c) / 6) * (X 0 * C (a:ℂ)⁻¹)^2
  have hf : F ≠ 0 := by
    intro h
    have h' := congrArg (eval ![(0:ℂ),1,0]) h
    have nb : (b:ℂ) ≠ 0 := by exact_mod_cast (ha.trans hab).ne'
    simp [F,nb] at h'
  obtain ⟨D,n,h⟩ := simple_general ha hab hbc
  refine ⟨X 0 * X 1 * E * F * D, mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) he) hf) n, fun y hy => ?_⟩
  simp only [map_mul,eval_X,mul_ne_zero_iff] at hy
  obtain ⟨⟨⟨⟨hA,hB⟩,hE⟩,hF⟩,hD⟩ := hy
  refine ⟨hA,hB,?_,fun _ => ?_,h y hD⟩
  · simpa [E,g,sub_ne_zero] using hE
  · simpa [F,div_eq_mul_inv,sub_ne_zero] using hF

end Recovery
end MSW
