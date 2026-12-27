module
public import MSW.BezSection

@[expose] public section
noncomputable section
namespace MSW.Bez
open MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra

variable {a b c n : ℕ} {A B C H p : P4}
variable {I J : Ideal P4}

/-!
Dimension of a homogeneous piece of a quotient. Working inside the
ungraded quotient also records the images after imposing H=1.
-/
def piece (I : Ideal P4) (n : ℕ) : Submodule ℂ (P4 ⧸ I) :=
  (homogeneousSubmodule (Fin 4) ℂ n).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap

instance finite_piece (I : Ideal P4) (n : ℕ) : Module.Finite ℂ (piece I n) := by
  have := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 4) ℂ n)
  exact Module.Finite.map _ _

lemma mem_piece {x : P4 ⧸ I} :
    x ∈ piece I n ↔ ∃ f : P4, f.IsHomogeneous n ∧ Ideal.Quotient.mk I f = x := by
  exact Submodule.mem_map

def hilb (I : Ideal P4) (n : ℕ) : ℕ := finrank ℂ (piece I n)

def push (h : I ≤ J) (n : ℕ) : piece I n →ₗ[ℂ] (P4 ⧸ J) :=
  (Ideal.Quotient.factorₐ ℂ h).toLinearMap.domRestrict _

lemma push_apply (h : I ≤ J) (x : piece I n) {p : P4} (e : Ideal.Quotient.mk I p = x.val) :
    push h n x = Ideal.Quotient.mk J p := by
  change Ideal.Quotient.factor h x.val = _
  rw [←e, Ideal.Quotient.factor_mk]

lemma range_push (h : I ≤ J) (n : ℕ) : (push h n).range = piece J n := by
  ext y
  rw [LinearMap.mem_range, mem_piece]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨f,hf,e⟩ := mem_piece.mp x.property
    exact ⟨f,hf,(push_apply h x e).symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨⟨_,mem_piece.mpr ⟨f,hf,rfl⟩⟩,push_apply h _ rfl⟩

def multi (I : Ideal P4) (ha : A.IsHomogeneous a) (n : ℕ) :
    piece I n →ₗ[ℂ] piece I (a+n) :=
  ((LinearMap.mulLeft ℂ (Ideal.Quotient.mk I A)).domRestrict _).codRestrict _ (by
    intro x
    obtain ⟨f,hf,e⟩ := mem_piece.mp x.property
    refine mem_piece.mpr ⟨_,ha.mul hf,?_⟩
    rw [map_mul,e]
    rfl)

lemma multi_apply (ha : A.IsHomogeneous a) (x : piece I n) {f : P4}
    (e : Ideal.Quotient.mk I f = x.val) :
    (multi I ha n x).val = Ideal.Quotient.mk I (A*f) := by
  rw [map_mul,e]
  rfl

lemma multi_inj (ha : A.IsHomogeneous a) (reg : Regular I A) (n : ℕ) :
    Function.Injective (multi I ha n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f,hf,e⟩ := mem_piece.mp x.property
  have eq := multi_apply ha x e
  rw [hx, Submodule.coe_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at eq
  apply Subtype.ext
  exact e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (reg f eq))

lemma ker_push (hi : I.IsHomogeneous (homogeneousSubmodule (Fin 4) ℂ))
    (ha : A.IsHomogeneous a) (n : ℕ) :
    (push (le_sup_right : I ≤ Ideal.span {A} ⊔ I) (a+n)).ker = (multi I ha n).range := by
  let J := Ideal.span {A} ⊔ I
  have le : I ≤ J := le_sup_right
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    obtain ⟨f,hf,e⟩ := mem_piece.mp x.property
    have hh := (push_apply le x e).symm.trans hx
    obtain ⟨r,hr,q,hq,eq⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh)
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hr
    have ee := congrArg (homogeneousComponent (a+n)) eq
    rw [map_add,hc_mul ha,homogeneousComponent_eq_self hf] at ee
    refine ⟨⟨_,mem_piece.mpr ⟨_,homogeneousComponent_isHomogeneous n u,rfl⟩⟩,?_⟩
    apply Subtype.ext
    rw [multi_apply ha _ (f:=homogeneousComponent n u) rfl,←e,←ee,map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hi hq _),add_zero]
  · rintro ⟨y,rfl⟩
    obtain ⟨f,hf,e⟩ := mem_piece.mp y.property
    rw [push_apply le _ (multi_apply ha y e).symm,Ideal.Quotient.eq_zero_iff_mem]
    exact (le_sup_left : Ideal.span {A} ≤ J) (Ideal.mem_span_singleton.mpr ⟨_,rfl⟩)

theorem hilb_step (hi : I.IsHomogeneous (homogeneousSubmodule (Fin 4) ℂ))
    (ha : A.IsHomogeneous a) (reg : Regular I A) (n : ℕ) :
    hilb (Ideal.span {A} ⊔ I) (a+n) + hilb I n = hilb I (a+n) := by
  have h := (push (le_sup_right : I ≤ Ideal.span {A} ⊔ I) (a+n)).finrank_range_add_finrank_ker
  rw [range_push, ker_push hi ha, LinearMap.finrank_range_of_inj (multi_inj ha reg n)] at h
  exact h


lemma hilb_zero (h : (1 : P4) ∉ I) : hilb I 0 = 1 := by
  have hn : Ideal.Quotient.mk I 1 ≠ 0 := fun e ↦ h (Ideal.Quotient.eq_zero_iff_mem.mp e)
  unfold hilb piece
  rw [homogeneousSubmodule_zero,Submodule.one_eq_span,Submodule.map_span,Set.image_singleton]
  exact finrank_span_singleton hn

lemma hilb_irrelevant (h : ∀ i : Fin 4, X i ∈ I) (n : ℕ) : hilb I (1+n) = 0 := by
  have he (p : P4) : Ideal.Quotient.mk I p = Ideal.Quotient.mk I (MvPolynomial.C (eval 0 p)) := by
    induction p using MvPolynomial.induction_on with
    | C => simp
    | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, map_add]
    | mul_X p i _ => simp [Ideal.Quotient.eq_zero_iff_mem.mpr (h i)]
  unfold hilb
  apply Submodule.finrank_eq_zero.mpr
  refine le_bot_iff.mp ?_
  intro x hx
  obtain ⟨f,hf,rfl⟩ := mem_piece.mp hx
  have hz : eval 0 f = 0 := by simpa using hf.eval_smul 0 0
  rw [he f,hz,map_zero,map_zero]; exact Submodule.zero_mem _

lemma hilb_vars (n : ℕ) : hilb (Ideal.span {X 2,X 1,X 0}) n = 1 := by
  induction n with
  | zero =>
    apply hilb_zero
    have he : (Ideal.span {X 2,X 1,X 0} : Ideal P4) ≤ RingHom.ker (eval 0) := by
      apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl <;> simp
    intro hm
    have hz := RingHom.mem_ker.mp (he hm)
    simp at hz
  | succ n ih =>
    have hc := regular_vars.2.2.2
    have hi := hilb_step (homogeneous_ideal_triple (isHomogeneous_X ℂ _) (isHomogeneous_X ℂ _)
      (isHomogeneous_X ℂ _)) (isHomogeneous_X ℂ _) hc n
    have hI : ∀ i : Fin 4, (X i : P4) ∈ Ideal.span {X 3} ⊔ Ideal.span {X 2,X 1,X 0} := by
      rw [←Ideal.span_insert]
      intro i
      apply Ideal.subset_span
      fin_cases i <;> simp
    rw [hilb_irrelevant hI n,zero_add,ih,add_comm] at hi
    exact hi.symm

/-- The third difference with arbitrary steps follows from unit steps. -/
def diff (a : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ := f (a+n) - f n

lemma diff_comm (a b : ℕ) (f : ℕ → ℤ) : diff a (diff b f) = diff b (diff a f) := by
  funext n
  simp only [diff, ← Nat.add_assoc, Nat.add_comm b a]
  ring

lemma diff_const (a : ℕ) (f : ℕ → ℤ) {m : ℤ} (h : ∀ n, diff 1 f n = m) (n : ℕ) :
    diff a f n = a*m := by
  induction a with
  | zero => simp [diff]
  | succ a ih =>
    have h' := h (a+n)
    unfold diff at *
    rw [show a.succ+n = 1+(a+n) by omega, Nat.cast_succ]
    linear_combination h' + ih

lemma diff_three (a b c : ℕ) (f : ℕ → ℤ) (h : ∀ n, diff 1 (diff 1 (diff 1 f)) n = 1)
    (n : ℕ) : diff c (diff b (diff a f)) n = a*b*c := by
  have ha (k : ℕ) : diff 1 (diff 1 (diff a f)) k = a := by
    rw [diff_comm 1 a f, diff_comm 1 a, diff_const _ _ h, mul_one]
  have hb (k : ℕ) : diff 1 (diff b (diff a f)) k = b*a := by
    rw [diff_comm 1 b, diff_const _ _ ha]
  rw [diff_const _ _ hb]
  ring

theorem hilb_three (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b)
    (hc : C.IsHomogeneous c)
    (ra : Regular ⊥ A) (rb : Regular (Ideal.span {A}) B)
    (rc : Regular (Ideal.span {A,B}) C) (n : ℕ) :
    diff c (diff b (diff a fun i ↦ (hilb ⊥ i : ℤ))) n =
      hilb (Ideal.span {A,B,C}) (a+(b+(c+n))) := by
  have hi : (Ideal.span {A}).IsHomogeneous (homogeneousSubmodule (Fin 4) ℂ) := by
    apply Ideal.homogeneous_span
    rintro _ (rfl : _ = A)
    exact ⟨a,ha⟩
  have hj : (Ideal.span {A,B}).IsHomogeneous (homogeneousSubmodule (Fin 4) ℂ) := by
    apply Ideal.homogeneous_span
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|he
    · exact ⟨_,ha⟩
    · obtain rfl := Set.mem_singleton_iff.mp he
      exact ⟨_,hb⟩
  have e2 : Ideal.span {B} ⊔ Ideal.span {A} = Ideal.span {A,B} := by
    rw [←Ideal.span_insert, Set.pair_comm]
  have e3 : Ideal.span {C} ⊔ Ideal.span {A,B} = Ideal.span {A,B,C} := by
    rw [←Ideal.span_insert]
    congr 1
    ext x
    simp; tauto
  have first (k : ℕ) : diff a (fun i ↦ (hilb ⊥ i : ℤ)) k = hilb (Ideal.span {A}) (a+k) := by
    have h := hilb_step (Ideal.IsHomogeneous.bot _) ha ra k
    rw [sup_bot_eq] at h
    simp only [diff]
    omega
  have second (k : ℕ) : diff b (diff a fun i ↦ (hilb ⊥ i : ℤ)) k =
      hilb (Ideal.span {A,B}) (a+(b+k)) := by
    have h := hilb_step hi hb rb (a+k)
    rw [e2, Nat.add_left_comm b a] at h
    rw [diff,first,first]
    omega
  have h := hilb_step hj hc rc (a+(b+n))
  rw [e3, Nat.add_left_comm c a, Nat.add_left_comm c b] at h
  rw [diff,second,second]
  omega

theorem hilb_stable (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b)
    (hc : C.IsHomogeneous c)
    (ra : Regular ⊥ A) (rb : Regular (Ideal.span {A}) B)
    (rc : Regular (Ideal.span {A,B}) C) (n : ℕ) (hn : a+b+c ≤ n) :
    hilb (Ideal.span {A,B,C}) n = a*b*c := by
  have first (k : ℕ) : diff 1 (diff 1 (diff 1 fun i ↦ (hilb ⊥ i : ℤ))) k = 1 := by
    obtain ⟨h1,h2,h3,_⟩ := regular_vars
    rw [Set.pair_comm] at h3
    have hh := hilb_three (isHomogeneous_X ℂ _) (isHomogeneous_X ℂ _) (isHomogeneous_X ℂ _)
      h1 h2 h3 k
    rw [hh,show ({X 0,X 1,X 2} : Set P4) = {X 2,X 1,X 0} by ext; simp; tauto,hilb_vars]
    simp
  have h := hilb_three ha hb hc ra rb rc (n-(a+b+c))
  rw [show a+(b+(c+(n-(a+b+c)))) = n by omega, diff_three a b c _ first] at h
  exact_mod_cast h.symm

end MSW.Bez
