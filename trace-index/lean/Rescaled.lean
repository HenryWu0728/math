import ConeCriteria
import Figure
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}

set_option synthInstance.maxHeartbeats 1000000

/-- Products of the rescaled degree-one module. -/
def scaledPower (S : TraceIndex.Semigroup) (α : PowerSeries K) (i : ℕ) (f : PowerSeries K) :=
  ∃ g, Supp (Power S i) g ∧ f=α^i*g

theorem scaled_square (S : TraceIndex.Semigroup) (α : PowerSeries K) :
    Product (rescaleModule S α) (rescaleModule S α) = scaledPower S α 2 := by
  funext f
  apply propext
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0,supp_zero,(mul_zero _).symm⟩
    | term hu hv =>
      obtain ⟨u,hu,rfl⟩ := hu
      obtain ⟨v,hv,rfl⟩ := hv
      exact ⟨u*v,pow_product.mp (.term hu hv),by rw [sq,mul_mul_mul_comm α u]⟩
    | add _ _ ih ik =>
      obtain ⟨u,hu,rfl⟩ := ih
      obtain ⟨v,hv,rfl⟩ := ik
      exact ⟨_,supp_add hu hv,(mul_add _ _ _).symm⟩
  rintro ⟨g,hg,rfl⟩
  have h := (pow_product (i:=1) (j:=1)).mpr hg
  clear hg
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | term hu hv =>
    rw [sq,mul_mul_mul_comm]
    exact .term ⟨_,hu,rfl⟩ ⟨_,hv,rfl⟩
  | add _ _ ih ik => rw [mul_add]; exact .add ih ik

def scaledSubmodule (S : TraceIndex.Semigroup) (α : PowerSeries K) (i : ℕ) :
    Submodule (ringOf S K) (PowerSeries K) where
  carrier := {f | scaledPower S α i f}
  zero_mem' := ⟨0,supp_zero,(mul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,supp_add hf hg,(mul_add _ _ _).symm⟩
  smul_mem' := by
    rintro r _ ⟨f,hf,rfl⟩
    exact ⟨r.val*f,supp_mul (stablePow S i) r.property hf,mul_left_comm _ _ _⟩

theorem scaled_equiv (S : TraceIndex.Semigroup) {α : PowerSeries K} (ne : α≠0) (i : ℕ) :
    Nonempty (canonicalPower S K i ≃ₗ[ringOf S K] scaledSubmodule S α i) := by
  let l : canonicalPower S K i →ₗ[ringOf S K] scaledSubmodule S α i :=
    { toFun := fun f => ⟨α^i*f.val,f.val,f.property,rfl⟩
      map_add' := fun f g => Subtype.ext (mul_add (α^i) f.val g.val)
      map_smul' := fun r f => Subtype.ext (mul_left_comm (α^i) r.val f.val) }
  refine ⟨LinearEquiv.ofBijective l ⟨?_,?_⟩⟩
  · intro u v h
    exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero i ne)
      (show α^i*u.val=α^i*v.val from congrArg Subtype.val h))
  rintro ⟨_,f,hf,rfl⟩
  exact ⟨⟨f,hf⟩,rfl⟩

theorem inverse_linear_coeff {α : PowerSeries K} (h : (1+X)*α=1) :
    coeff K 1 (α^2) = -(2:K) := by
  have hu : (1+X)*((1+X)*α^2)=1 := by
    rw [← mul_assoc,← sq,← mul_pow,h,one_pow]
  rw [add_mul,one_mul,add_mul,one_mul] at hu
  have e0 := congrArg (constantCoeff K) hu
  simp at e0
  have e1 := congrArg (coeff K 1) hu
  have shift : ∀ f : PowerSeries K, coeff K 1 (X*f)=constantCoeff K f := by
    intro f
    rw [mul_comm,coeff_succ_mul_X,coeff_zero_eq_constantCoeff_apply]
  rw [map_add,map_add,shift,shift,map_add,map_mul,constantCoeff_X,zero_mul,add_zero,
    coeff_one,if_neg (by decide : 1≠0)] at e1
  have eq : constantCoeff K (α^2)=1 := by simpa using e0
  rw [eq,add_assoc,one_add_one_eq_two] at e1
  exact eq_neg_of_add_eq_zero_left e1

theorem rowC_shift (K : Type) [Field K] : Iso RowC8.S K 2 := by
  have layout : Layout RowC8.S 2 8 1 21 := by
    intro t
    rw [← RowC8.atoms.2]
    simp [InAP]
    constructor
    · intro h
      by_cases ht : t=21
      · exact .inr ht
      exact .inl ⟨t-8,by omega,by omega⟩
    rintro (⟨i,hi,he⟩|h) <;> omega
  have f : Family RowC8.S 2 8 1 21 :=
    ⟨by decide,by decide,.C (p:=2) (by decide) rfl rfl,layout_generates layout⟩
  have v := sufficiency (by decide) f
  have c : Classified3 RowC8.S 2 :=
    ⟨layout_count layout f.positive v.outside,v.index,RowC8.type_count⟩
  exact (iso_translate RowC8.least_pos).mpr (translate_three (by decide) c RowC8.least_pos)

theorem remark_5_3 (K : Type) [Field K] [CharZero K] :
    let α := (1+(X : PowerSeries K))⁻¹
    rescaleModule RowC8.S α 1 ∧
    Nonempty (scaledSubmodule RowC8.S α 2 ≃ₗ[ringOf RowC8.S K] maximal RowC8.S K) ∧
    ∃ f, Product (rescaleModule RowC8.S α) (rescaleModule RowC8.S α) f ∧
      coeff K 11 (X^8*f)= -(2:K) ∧ X^8*f∉maximal RowC8.S K := by
  let α := (1+(X : PowerSeries K))⁻¹
  have inv : (1+X)*α=1 := PowerSeries.mul_inv_cancel _ (by simp)
  have nz : α≠0 := by
    intro h
    rw [h,mul_zero] at inv
    exact zero_ne_one inv
  obtain ⟨l⟩ := scaled_equiv RowC8.S nz 2
  obtain ⟨j⟩ := rowC_shift K
  have ht : Power RowC8.S 1 1 := power_of_sum (.cons (RowC8.offsets.mpr (by decide)) .nil)
  have hx : Supp (Power RowC8.S 1) (X : PowerSeries K) := by
    simpa only [pow_one] using (supp_X (K:=K)).mpr ht
  have h11 : coeff K 11 (X^8*(α^2*X^2))= -(2:K) := by
    rw [mul_left_comm,← pow_add,mul_comm,coeff_X_pow_mul',if_pos (by decide : 8+2≤11)]
    exact inverse_linear_coeff inv
  refine ⟨⟨1+X,supp_add (supp_one.mpr (power_zero _ _)) hx,by rw [mul_comm]; exact inv.symm⟩,
    ⟨l.symm.trans j⟩,α^2*X^2,?_,h11,?_⟩
  · rw [scaled_square]
    exact ⟨_,supp_X.mpr (power_product ht ht),rfl⟩
  intro hm
  have hn : coeff K 11 (X^8*(α^2*X^2))≠0 := by rw [h11]; exact neg_ne_zero.mpr two_ne_zero
  have mem : RowC8.mem 11 := ((show Supp (M RowC8.S) _ from hm) 11 hn).1
  unfold RowC8.mem at mem
  omega

end TraceIndex.Series
