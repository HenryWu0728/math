module

public import CKW.Coprime
public import CKW.Socle
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Ideal

@[expose] public section

noncomputable section
namespace CKW
variable {a b c : ℕ}

open MvPolynomial

lemma zero_proper {s : Set P} (h : ∀ f ∈ s, eval (fun _ ↦ (0:ℂ)) f = 0) :
    Ideal.span s ≠ (⊤ : Ideal P) := by
  have hl : Ideal.span s ≤ RingHom.ker (eval (fun _ ↦ (0:ℂ))) := Ideal.span_le.mpr h
  intro e
  have h1 : (1:P) ∈ Ideal.span s := by rw [e];trivial
  have H := RingHom.mem_ker.mp (hl h1)
  simp at H

lemma proper (h : Degrees a b c) : equations ℂ a b c ≠ ⊤ := by
  apply zero_proper
  simp [powerSum,zero_pow h.ap.ne',zero_pow (h.ap.trans h.ab).ne',
    zero_pow ((h.ap.trans h.ab).trans h.bc).ne']

lemma socle_sum (ap : 0<a) (ab : a<b) (f : P)
    (h : ∀ i : Fin 3, X i*f ∈ Ideal.span {powerSum ℂ a,powerSum ℂ b}) :
    f ∈ Ideal.span {powerSum ℂ a,powerSum ℂ b} := by
  have ha : ¬ (X 0:P) ∣ powerSum ℂ a := by
    rintro ⟨g,e⟩
    have hh := congrArg (eval (![0,1,0] : Fin 3 → ℂ)) e
    simp [powerSum,zero_pow ap.ne'] at hh
  have hx : ¬ (X 0:P) ∣ X 1 := by
    rintro ⟨g,e⟩
    have hh := congrArg (eval (![0,1,0] : Fin 3 → ℂ)) e
    simp at hh
  have hp : (Ideal.span {X 0,X 1} : Ideal P).IsPrime := by
    simpa using (span_X_image_isPrime (R:=ℂ) ({0,1} : Set (Fin 3)))
  have hz : X 2 ∉ (Ideal.span {X 0,X 1} : Ideal P) := by
    intro e
    obtain ⟨r,s,hr⟩ := Ideal.mem_span_pair.mp e
    have hh := congrArg (eval (![0,0,1] : Fin 3 → ℂ)) hr
    simp at hh
  exact socle (sum_ne a) (fun _ e ↦ (coprime ab).dvd_of_dvd_mul_left e)
    (fun _ e ↦ (prime_X.dvd_or_dvd e).resolve_left ha)
    (fun _ e ↦ (prime_X.dvd_or_dvd e).resolve_left hx)
    (fun _ e ↦ (hp.mem_or_mem e).resolve_left hz)
    prime_X.ne_zero (h 0) (h 1) (h 2)

theorem sufficient (h : Degrees a b c) (hd : 6 ∣ a*b*c) :
    RingTheory.Sequence.IsRegular P [powerSum ℂ a,powerSum ℂ b,powerSum ℂ c] := by
  refine regular_three.mpr ⟨sum_ne a,fun _ e ↦ (coprime h.ab).dvd_of_dvd_mul_left e,?_,proper h⟩
  intro f hf
  let I : Ideal P := Ideal.span {powerSum ℂ a,powerSum ℂ b}
  have aux (i : Fin 3) : ∃ n : ℕ, (X i)^n*f ∈ I := by
    obtain ⟨n,hn⟩ := complex_power h hd i
    have e : (X i)^n ∈ Ideal.span (insert (powerSum ℂ c) {powerSum ℂ a,powerSum ℂ b}) := by
      rw [show insert (powerSum ℂ c) {powerSum ℂ a,powerSum ℂ b} =
        ({powerSum ℂ a,powerSum ℂ b,powerSum ℂ c} : Set P) by ext;simp;tauto]
      exact hn
    obtain ⟨r,z,hz,he⟩ := Ideal.mem_span_insert.mp e
    refine ⟨n,?_⟩
    rw [he,add_mul,mul_assoc]
    exact I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_right _ hz)
  obtain ⟨i,hi⟩ := aux 0
  obtain ⟨j,hj⟩ := aux 1
  obtain ⟨k,hk⟩ := aux 2
  apply remove_powers I _ f hi hj hk
  intro g h1 h2 h3
  apply socle_sum h.ap h.ab
  intro l;fin_cases l
  · exact h1
  · exact h2
  · exact h3
