module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
namespace CKW
open RingTheory RingTheory.Sequence
variable {R : Type*} [CommRing R] [IsDomain R]
variable {A B C : R}

omit [IsDomain R] in
lemma regular_prior (I : Ideal R) (a : R) :
    IsSMulRegular (R ⧸ (I • (⊤ : Submodule R R))) a ↔ ∀ x : R, a*x ∈ I → x ∈ I := by
  have eq : I • (⊤ : Submodule R R) = I := Ideal.mul_top I
  rw [eq,isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (h (Ideal.Quotient.mk I x) (Ideal.Quotient.eq_zero_iff_mem.mpr hx))
  · intro h y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    intro hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h x (Ideal.Quotient.eq_zero_iff_mem.mp hx))

lemma regular_three :
    RingTheory.Sequence.IsRegular R [A,B,C] ↔
    A ≠ 0 ∧ (∀ x, A ∣ B*x → A ∣ x) ∧
    (∀ x, C*x ∈ Ideal.span {A,B} → x ∈ Ideal.span {A,B}) ∧
    Ideal.span {A,B,C} ≠ (⊤ : Ideal R) := by
  have eq1 : Ideal.ofList [A] = Ideal.span {A} := by unfold Ideal.ofList;congr 1;ext;simp
  have eq2 : Ideal.ofList [A,B] = Ideal.span {A,B} := by unfold Ideal.ofList;congr 1;ext;simp
  have eq3 : Ideal.ofList [A,B,C] = Ideal.span {A,B,C} := by unfold Ideal.ofList;congr 1;ext;simp
  have eq : Ideal.ofList [A,B,C] • (⊤ : Submodule R R) = Ideal.span {A,B,C} :=
    (Ideal.mul_top _).trans eq3
  rw [Sequence.isRegular_iff,eq,ne_comm]
  change IsWeaklyRegular R ([A,B] ++ [C]) ∧ _ ↔ _
  rw [isWeaklyRegular_append_iff,isWeaklyRegular_singleton_iff,eq2,regular_prior]
  change (IsWeaklyRegular R ([A] ++ [B]) ∧ _) ∧ _ ↔ _
  rw [isWeaklyRegular_append_iff,isWeaklyRegular_singleton_iff,isWeaklyRegular_singleton_iff,
    eq1,regular_prior]
  simp only [Ideal.mem_span_singleton,isSMulRegular_iff_right_eq_zero_of_smul,smul_eq_mul,
    and_assoc]
  have h : (∀ x, A*x=0 → x=0) ↔ A ≠ 0 := by
    constructor
    · intro h e;exact one_ne_zero (h 1 (by rw [e,zero_mul]))
    · intro h x hx;exact (mul_eq_zero.mp hx).resolve_left h
  rw [h]

/-- A proper two-generated ideal cannot contain a regular triple. -/
lemma two_generators {u v : R} (reg : RingTheory.Sequence.IsRegular R [A,B,C])
    (huv : Ideal.span {u,v} ≠ (⊤ : Ideal R))
    (ha : A ∈ Ideal.span {u,v}) (hb : B ∈ Ideal.span {u,v}) (hc : C ∈ Ideal.span {u,v}) :
    False := by
  obtain ⟨hna,hb',hc',_⟩ := regular_three.mp reg
  obtain ⟨p,q,h1⟩ := Ideal.mem_span_pair.mp ha
  obtain ⟨r,s,h2⟩ := Ideal.mem_span_pair.mp hb
  obtain ⟨w,z,h3⟩ := Ideal.mem_span_pair.mp hc
  have H : C*(p*s-q*r) ∈ Ideal.span {A,B} := by
    refine Ideal.mem_span_pair.mpr ⟨s*w-r*z,p*z-q*w,?_⟩
    linear_combination (p*s-q*r)*h3-(s*w-r*z)*h1-(p*z-q*w)*h2
  obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp (hc' _ H)
  obtain ⟨k,hk⟩ := hb' (q+b*u) ⟨s-a*u,by linear_combination u*e+s*h1-q*h2⟩
  obtain ⟨l,hl⟩ := hb' (p-b*v) ⟨r+a*v,by linear_combination -v*e+r*h1-p*h2⟩
  apply huv
  apply (Ideal.eq_top_iff_one _).mpr
  refine Ideal.mem_span_pair.mpr ⟨l,k,?_⟩
  apply mul_left_cancel₀ hna
  linear_combination h1-u*hl-v*hk
