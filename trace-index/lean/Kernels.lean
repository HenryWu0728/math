import ExactSequence
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}


def OverBasis (S : TraceIndex.Semigroup) (x : ℕ) := Over S x ∧ ¬ Extended S x

theorem over_coordinates (K : Type) [Field K] (S : TraceIndex.Semigroup) :
    (∀ u : Space K (OverBasis S), ∃ f, f∈overring S K ∧ project (OverBasis S) f=u) ∧
    (∀ f : PowerSeries K, f∈overring S K → (project (OverBasis S) f=0 ↔
      Product (Supp (M S)) (RingElements (overring S K)) f)) := by
  rw [show RingElements (overring S K)=Supp (Over S) from rfl,product_ext]
  exact ⟨project_onto (Q:=Over S) (fun _ h => h.1),fun _ h =>
    project_kernel (Q:=Over S) (fun _ => Iff.rfl) h⟩

theorem project_change {V : ℕ → Prop} (hf : Supp V f)
    (h : ∀ t, Q t → V t → P t) :
    shiftCoords P Q 0 (project P f)=project Q f := by
  funext t
  by_cases hp : P t.val
  · rw [same_at _ t hp]
    rfl
  rw [zero_off _ t hp]
  change 0=coeff K t.val f
  exact (Classical.byContradiction (fun hn => hp (h _ t.property (hf _ hn)))).symm

theorem project_over (hf : Actual S K i f) :
    shiftCoords (Minimal S i) (OverBasis S) 0 (project (Minimal S i) f) =
      project (OverBasis S) f := by
  rw [actual_iff] at hf
  exact project_change hf (fun _ hq hp => survives_minimal hp hq.2)

theorem project_X (hf : Actual S K i f) (le : i≤j) :
    shiftCoords (Minimal S i) (Minimal S j) 0 (project (Minimal S i) f) =
      project (Minimal S j) f := by
  rw [actual_iff] at hf
  refine project_change hf ?_
  intro x hm hp
  refine ⟨hp,?_⟩
  rintro ⟨u,v,hu,hv,he⟩
  exact hm.2 ⟨_,_,power_mono le hu,hv,he⟩

theorem torsion_kernel (u : Space K (Minimal S i)) :
    (shiftCoords (Minimal S i) (OverBasis S) 0 u=0 ↔
      ∃ j, i≤j ∧ shiftCoords (Minimal S i) (Minimal S j) 0 u=0) := by
  obtain ⟨f,hf,rfl⟩ := (fiber_coordinates K S i).1 u
  rw [project_over hf]
  have hpow := hf
  rw [actual_iff] at hpow
  have ho : Supp (Over S) f := supp_mono (fun _ h => ⟨_,h⟩) hpow
  rw [project_kernel (P:=OverBasis S) (R:=Extended S) (fun _ => Iff.rfl) ho]
  constructor
  · intro he
    obtain ⟨k,hk⟩ := bounded_over S
    have le : i≤i+k := by omega
    refine ⟨i+k,le,?_⟩
    rw [project_X hf le]
    have hfj : Actual S K (i+k) f := by
      rw [actual_iff]
      exact supp_mono (fun _ => power_mono le) hpow
    apply ((fiber_coordinates K S _).2 f hfj).mpr
    rw [actual_iff,support_product (highM S) (stablePow S _)]
    intro t ht
    obtain ⟨v,w,hv,hw,et⟩ := he _ ht
    exact ⟨v,w,hv,power_mono (by omega) (hk _ hw),et⟩
  rintro ⟨j,le,hj⟩
  rw [project_X hf le] at hj
  have hfj : Actual S K j f := by
    rw [actual_iff]
    exact supp_mono (fun _ => power_mono le) hpow
  have mem := ((fiber_coordinates K S j).2 _ hfj).mp hj
  rw [actual_iff,support_product (highM S) (stablePow S _)] at mem
  intro t ht
  obtain ⟨v,w,hv,hw,et⟩ := mem _ ht
  exact ⟨v,w,hv,⟨_,hw⟩,et⟩

theorem D_is_kernel (K : Type) [Field K] (S : TraceIndex.Semigroup) (i : ℕ) :
    LinearMap.range (shiftCoords (K:=K) (TorsionExp S i) (Minimal S i) 0) =
      LinearMap.ker (shiftCoords (Minimal S i) (OverBasis S) 0) := by
  classical
  ext u
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨v,rfl⟩
    funext x
    by_cases hp : Minimal S i x.val
    · rw [same_at _ x hp]
      exact zero_off v _ (fun ht => x.property.2 (torsion_iff.mp ht).2)
    exact zero_off _ _ hp
  intro h
  refine ⟨fun t => u ⟨_,t.property.1⟩,?_⟩
  funext x
  by_cases ht : TorsionExp S i x.val
  · rw [same_at _ x ht]
  rw [zero_off _ x ht]
  have ho : OverBasis S x.val := ⟨⟨_,x.property.1⟩,
    fun he => ht (torsion_iff.mpr ⟨x.property,he⟩)⟩
  have hh := congrFun h ⟨_,ho⟩
  rw [same_at _ (⟨_,ho⟩ : {t // OverBasis S t}) x.property] at hh
  exact hh.symm

end TraceIndex.Series
