import Series
open PowerSeries
namespace TraceIndex.Series
set_option synthInstance.maxHeartbeats 1000000
variable {K : Type} [Field K] {S : TraceIndex.Semigroup}
variable {P Q : ℕ → Prop} {f g : PowerSeries K} {i j n x e q : ℕ}

noncomputable def multMap (hA : Stable S P) (hB : Stable S Q)
    (g : PowerSeries K) (h : ∀ f, Supp P f → Supp Q (f*g)) :
    moduleOf K hA →ₗ[ringOf S K] moduleOf K hB where
  toFun f := ⟨f.val*g,h _ f.property⟩
  map_add' f k := Subtype.ext (add_mul f.val k.val g)
  map_smul' r f := Subtype.ext (mul_assoc r.val f.val g)

theorem stableH (S : TraceIndex.Semigroup) : Stable S S.H := fun _ _ => S.add

/-- The sum of the images of all R-linear maps into R, represented
as series in the ambient power series ring. -/
inductive Trace (S : TraceIndex.Semigroup) (K : Type) [Field K] (j : ℕ) :
    PowerSeries K → Prop
  | zero : Trace S K j 0
  | image (φ : moduleOf K (stablePow S j) →ₗ[ringOf S K] moduleOf K (stableH S))
      (f : moduleOf K (stablePow S j)) : Trace S K j (φ f).val
  | add {f g} : Trace S K j f → Trace S K j g → Trace S K j (f+g)

theorem colon_iff :
    (∀ f : PowerSeries K, Supp (Power S j) f → Supp S.H (f*g)) ↔ Supp (I S j) g := by
  constructor
  · intro h i hi
    have hg := h 1 (supp_one.mpr (power_zero S j))
    rw [one_mul] at hg
    refine ⟨hg i hi,?_⟩
    intro t ht
    exact h _ (supp_X.mpr (power_of_sum ht)) (i+t) (by rw [coeff_X_pow_mul]; exact hi)
  intro hg f hf
  refine supp_mul (P := Power S j) (Q := I S j) ?_ hf hg
  rintro i k ⟨t,l,ht,hl,rfl⟩ hk
  rw [show t+l+k=k+t+l by omega]
  exact S.add (hk.2 _ ht) hl

theorem trace_iff : Trace S K j f ↔ Supp (T S j) f := by
  constructor
  · intro h
    induction h with
    | zero => exact supp_zero
    | add _ _ hi hj => exact supp_add hi hj
    | image φ u =>
      let one : moduleOf K (stablePow S j) := ⟨1,supp_one.mpr (power_zero S j)⟩
      have hg : Supp (I S j) (φ one).val := by
        apply colon_iff.mp
        intro g h
        have e := mul_by_map (stablePow S j) (stableH S) (power_zero S j) φ ⟨g,h⟩
        change (φ ⟨g,h⟩).val=g*(φ one).val at e
        rw [← e]
        exact (φ ⟨g,h⟩).property
      rw [mul_by_map (stablePow S j) (stableH S) (power_zero S j) φ u]
      refine supp_mul (P := Power S j) (Q := I S j) ?_ u.property hg
      rintro i k ⟨t,l,ht,hl,rfl⟩ hk
      refine ⟨k+l,t,⟨S.add hk.1 hl,?_⟩,ht,by omega⟩
      intro v hv
      rw [show k+l+v=k+v+l by omega]
      exact S.add (hk.2 _ hv) hl
  intro h
  apply decompose (P := SumB S j) (Q := I S j) (n := j*S.F+1)
    Trace.zero (fun _ _ => Trace.add)
  · intro t ht g hg
    exact Trace.image (multMap (stablePow S j) (stableH S) g (colon_iff.mpr hg))
      ⟨X^t,supp_X.mpr (power_of_sum ht)⟩
  intro i hi
  obtain ⟨a,t,ha,ht,he⟩ := h i hi
  exact ⟨_,_,Nat.lt_succ_of_le (sum_bound ht),ht,ha,by omega⟩

def TraceIndexAt (S : TraceIndex.Semigroup) (K : Type) [Field K] (q : ℕ) :=
  ∀ j, (∀ f : PowerSeries K, f ∈ maximal S K → Trace S K j f) ↔ j ≤ q

theorem index_bridge : TraceIndexAt S K q ↔ Index S q := by
  rw [index_iff]
  have aux : ∀ j, (∀ f : PowerSeries K, f ∈ maximal S K → Trace S K j f) ↔ Covers S j := by
    intro j
    constructor
    · intro h i hi
      exact (supp_X (K := K)).mp (trace_iff.mp (h _ (supp_X.mpr hi)))
    intro h f hf
    exact trace_iff.mpr (supp_mono h hf)
  unfold TraceIndexAt
  simp only [aux]

end TraceIndex.Series
