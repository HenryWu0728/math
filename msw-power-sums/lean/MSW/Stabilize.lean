module

public import MSW.BezSection

@[expose] public section
noncomputable section
namespace MSW
open MvPolynomial Bez

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Saturation by the powers of a single polynomial. -/
def saturate (I : Ideal P4) (u : P4) : Ideal P4 where
  carrier := {p | ∃ n : ℕ, p * u^n ∈ I}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro p q ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,?_⟩
    rw [add_mul]
    apply I.add_mem
    · rw [pow_add,← mul_assoc]
      exact I.mul_mem_right _ hm
    · rw [Nat.add_comm,pow_add,← mul_assoc]
      exact I.mul_mem_right _ hn
  smul_mem' := by
    rintro r p ⟨m,hm⟩
    refine ⟨m,?_⟩
    rw [smul_eq_mul,mul_assoc]
    exact I.mul_mem_left _ hm

theorem mem_saturate {I : Ideal P4} {u p : P4} :
    p ∈ saturate I u ↔ ∃ n : ℕ, p * u^n ∈ I := Iff.rfl

@[simp] theorem saturate_one (I : Ideal P4) : saturate I 1 = I := by
  ext p
  simp [mem_saturate]

private theorem colon_test {I : Ideal P4} {u p t : P4} {k : ℕ} :
    p ∈ (saturate I u).colon {t^k} ↔ ∃ n : ℕ, p * t^k * u^n ∈ I := by
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mem_saturate]

private theorem colon_increase {I : Ideal P4} {u t : P4} (k : ℕ) :
    (saturate I u).colon {t^k} ≤ (saturate I u).colon {t^(k+1)} := by
  intro p hp
  rw [Submodule.mem_colon_singleton,smul_eq_mul] at hp ⊢
  rw [pow_succ,←mul_assoc]
  exact Ideal.mul_mem_right _ _ hp

/-- Every class on the slice H = 1 has a representative of pure degree. -/
private theorem lift_form {J : Ideal P4} {H : P4} (hd : H.IsHomogeneous 1)
    (hj : H-1 ∈ J) (r : P4 ⧸ J) :
    ∃ (p : P4) (d : ℕ), p.IsHomogeneous d ∧ Ideal.Quotient.mk J p = r := by
  have hH : Ideal.Quotient.mk J H = 1 := by
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact hj
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective r
  induction f using MvPolynomial.induction_on' with
  | monomial t z => exact ⟨_,_,isHomogeneous_monomial z rfl,rfl⟩
  | add p q hp hq =>
    obtain ⟨f,n,hf,ef⟩ := hp
    obtain ⟨g,m,hg,eg⟩ := hq
    refine ⟨f*H^m + H^n*g, n+m, ?_, ?_⟩
    · exact IsHomogeneous.add (by simpa using hf.mul (hd.pow m))
        (by simpa using (hd.pow n).mul hg)
    · simp only [map_add,map_mul,map_pow,ef,eg,hH,one_pow,one_mul,mul_one]

/-- A homogeneous multiplier can be moved through the graded decomposition. -/
private theorem colon_part {I : Ideal P4} {u p t : P4} {k m : ℕ}
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin 4) ℂ))
    (ht : t.IsHomogeneous 1) (hu : u.IsHomogeneous m)
    (hp : p ∈ (saturate I u).colon {t^k}) (d : ℕ) :
    homogeneousComponent d p ∈ (saturate I u).colon {t^k} := by
  obtain ⟨n,hn⟩ := colon_test.mp hp
  rw [mul_assoc,mul_comm p] at hn
  have h := homogeneousComponent_mem_of_mem hi hn (1*k + m*n + d)
  rw [hc_mul ((ht.pow k).mul (hu.pow n)),mul_comm,← mul_assoc] at h
  exact colon_test.mpr ⟨n,h⟩

/-- The colon chain stabilizes at the same step after passing to H = 1.
The hypothesis on H excludes components missed by the slice. -/
theorem stabilize_slice {a b c m : ℕ} {A B C H t u : P4}
    (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b) (hc : C.IsHomogeneous c)
    (hd : H.IsHomogeneous 1) (ht : t.IsHomogeneous 1) (hu : u.IsHomogeneous m)
    (reg : ∀ q : P4, H*q ∈ Ideal.span {A,B,C} → q ∈ Ideal.span {A,B,C}) (k : ℕ) :
    let I := Ideal.span {A,B,C}
    let R := P4 ⧸ Ideal.span {A,B,C,H-1}
    let q := Ideal.Quotient.mk (Ideal.span {A,B,C,H-1})
    (saturate I u).colon {t^k} = (saturate I u).colon {t^(k+1)} ↔
      ∀ r : R, (∃ n : ℕ, r * q t ^ (k+1) * q u ^ n = 0) →
        ∃ n : ℕ, r * q t ^ k * q u ^ n = 0 := by
  intro I R q
  let J := Ideal.span {A,B,C,H-1}
  have hin : I ≤ J := by rw [show J = _ from add_four A B C (H-1)]; exact le_sup_right
  have hj : H-1 ∈ J := Ideal.subset_span (by simp)
  have aux (p : P4) (d : ℕ) (hp : p.IsHomogeneous d) (j : ℕ) :
      p ∈ (saturate I u).colon {t^j} ↔ ∃ n : ℕ, q p * q t ^ j * q u ^ n = 0 := by
    rw [colon_test]
    apply exists_congr
    intro n
    rw [← map_pow,← map_pow,← map_mul,← map_mul,Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => hin h, homogeneous_section ha hb hc hd reg
      ((hp.mul (ht.pow j)).mul (hu.pow n))⟩
  constructor
  · intro e r
    obtain ⟨p,d,hp,rfl⟩ := lift_form hd hj r
    rw [← aux p d hp,← aux p d hp,e]
    exact id
  · intro test
    apply le_antisymm (colon_increase _)
    intro p hp
    rw [← sum_homogeneousComponent p]
    apply Submodule.sum_mem
    intro i _
    have hi : (homogeneousComponent i p).IsHomogeneous i := homogeneousComponent_mem i p
    rw [aux _ _ hi]
    apply test
    rw [← aux _ _ hi]
    exact colon_part (homogeneous_ideal_triple ha hb hc) ht hu hp i

end MSW
