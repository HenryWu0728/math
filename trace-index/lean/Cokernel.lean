import Kernels
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}

variable {a b d w u : ℕ}

theorem min_zero (h : Minimal S 0 x) : x=0 := by
  obtain ⟨⟨t,k,ht,hk,eq⟩,hn⟩ := h
  cases ht
  by_cases p : 0<k
  · exact False.elim (hn ⟨0,k,power_zero _ _,⟨hk,p⟩,eq⟩)
  omega

theorem image_degree_zero (he : P e) (v : Space K P) :
    v ∈ LinearMap.range (shiftCoords (Minimal S 0) P e) ↔
      ∀ t : {x // P x}, t.val≠e → v t=0 := by
  classical
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨z,rfl⟩ t ne
    have no : ¬ (e≤t.val ∧ Minimal S 0 (t.val-e)) := by
      intro h
      have := min_zero h.2
      omega
    simp [shiftCoords,no]
  intro hv
  let z : Space K (Minimal S 0) := fun _ => v ⟨e,he⟩
  refine ⟨z,?_⟩
  funext t
  by_cases eq : t.val=e
  · obtain ⟨x,hx⟩ := t
    change x=e at eq
    subst x
    simp [shiftCoords,zero_class,z]
  have no : ¬ (e≤t.val ∧ Minimal S 0 (t.val-e)) := by
    intro h
    have := min_zero h.2
    omega
  simp [shiftCoords,no,hv t eq]

theorem cokernel_zero (K : Type) [Field K] (S : TraceIndex.Semigroup)
    (he : P e) (ct : Count P (1+u)) :
    let R := fun t => P t ∧ t≠e
    let ψ := shiftCoords (K:=K) P R 0
    LinearMap.range (shiftCoords (K:=K) (Minimal S 0) P e) = LinearMap.ker ψ ∧
      Function.Surjective ψ ∧ Module.finrank K (Space K R)=u := by
  classical
  let R := fun t => P t ∧ t≠e
  have sub : ∀ x, x=e → P x := by rintro _ rfl; exact he
  have one : Count (fun x => x=e) 1 := ⟨[e],by simp,rfl,by simp⟩
  have c : Count R u := by
    have k := count_diff ct one sub
    rw [show 1+u-1=u by omega] at k
    exact k
  have eq : ∀ y, R y ↔ ∃ x, P x ∧ ¬x=e ∧ y=0+x := by
    intro y; simp [R]
  refine ⟨?_,(shift_exact K sub eq).2.2,coordinate_dim K c⟩
  ext v
  rw [image_degree_zero he,LinearMap.mem_ker]
  constructor
  · intro h
    funext t
    rw [same_at _ t t.property.1]
    exact h _ t.property.2
  intro h t hn
  let y : {z // R z} := ⟨t.val,t.property,hn⟩
  have hy := congrFun h y
  rw [same_at _ y t.property] at hy
  exact hy

theorem corollary_6_2_zero (K : Type) [Field K] (law : TraceLaw S q a b d w u) :
    let P := BasisAt S q 0
    let R := fun t => P t ∧ t≠a
    let ψ := shiftCoords (K:=K) P R 0
    LinearMap.range (shiftCoords (K:=K) (Minimal S 0) P a) = LinearMap.ker ψ ∧
      Function.Surjective ψ ∧ Module.finrank K (Space K R)=u := by
  have gt := law.large
  have ct := law.dim 0
  rw [Nat.min_eq_left (by omega : 0+1≤w)] at ct
  have h0 : BasisAt S q 0 a := (law.width.2 _ _).mpr
    (.inr ⟨⟨0,by omega,by simp⟩,by simpa using law.width.1 0 (by omega)⟩)
  exact cokernel_zero K S h0 ct

theorem ring_saturation (K : Type) [Field K] (law : TraceLaw S q a b d w u) (i : ℕ) :
    Product (Colon S q) (Actual S K i) =
      Product (Supp (M S)) (RingElements (overring S K)) ↔ w-1≤i := by
  rw [stage_product,show RingElements (overring S K)=Supp (Over S) from rfl,
    product_ext,support_eq]
  exact law.full _

theorem ring_middle_trace (K : Type) [Field K] (hq : 2≤q)
    (h : Family S q a d b) (lo : q<j) (hi : j≤2*q) :
    Trace S K j = SumModule (Product (Supp (M S)) (Supp (M S)))
      (fun f => ∃ g, Supp S.H g ∧ f=X^b*g) := by
  have hb := (((sufficiency hq h).layout b).mpr (.inr rfl)).1
  funext f
  apply propext
  rw [trace_iff]
  rw [support_product (highM S) (stableM S)]
  constructor
  · intro hf
    let g := C K (coeff K b f)
    have hg : Supp S.H g := scalar_mem (A:=ringOf S K) (le_refl _) _
    refine ⟨f-X^b*g,X^b*g,?_,⟨_,hg,rfl⟩,by rw [sub_add_cancel]⟩
    intro t ht
    by_cases eq : t=b
    · subst t
      simp [coeff_X_pow_mul',g,coeff_C] at ht
    have hn : coeff K t f≠0 := by
      rw [map_sub,coeff_X_pow_mul'] at ht
      by_cases le : b≤t
      · simpa [le,g,coeff_C,show t-b≠0 by omega] using ht
      simpa [le] using ht
    exact ((middle_trace hq h lo hi).mp (hf t hn)).resolve_right eq
  rintro ⟨m,_,hm,⟨g,hg,rfl⟩,rfl⟩
  refine supp_add (supp_mono (fun _ hs => (middle_trace hq h lo hi).mpr (.inl hs)) hm) ?_
  refine supp_mul (P:=fun t => t=b) ?_ (supp_X.mpr rfl) hg
  rintro _ t rfl ht
  apply (middle_trace hq h lo hi).mpr
  by_cases hz : t=0
  · exact .inr (by omega)
  exact .inl ⟨_,_,hb,⟨ht,by omega⟩,rfl⟩

end TraceIndex.Series
