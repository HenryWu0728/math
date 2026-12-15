import EquationEight
import FiberShift
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}

variable {R : ℕ → Prop}

abbrev Space (K : Type) (P : ℕ → Prop) := {x // P x} → K

noncomputable def project (P : ℕ → Prop) : PowerSeries K →ₗ[K] Space K P where
  toFun f i := coeff K i.val f
  map_add' := by intro u v; funext i; simp
  map_smul' := by intro c u; funext i; simp

theorem coordinate_dim (K : Type) [Field K] (ct : Count P v) :
    Module.finrank K (Space K P)=v := by
  classical
  obtain ⟨A,nd,rfl,ma⟩ := ct
  let m : Fin A.length → {t // P t} := fun i =>
    ⟨A.get i,(ma _).mp (List.mem_iff_get.mpr ⟨i,rfl⟩)⟩
  have bij : Function.Bijective m := by
    constructor
    · exact fun _ _ h => List.nodup_iff_injective_get.mp nd (congrArg Subtype.val h)
    rintro ⟨x,hx⟩
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp ((ma x).mpr hx)
    exact ⟨i,Subtype.ext eq⟩
  let E := Equiv.ofBijective m bij
  let l : Space K P ≃ₗ[K] (Fin A.length → K) :=
    { toFun := fun u i => u (E i)
      invFun := fun w x => w (E.symm x)
      left_inv := by intro u; funext i; simp
      right_inv := by intro w; funext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  simpa [Module.finrank_pi] using l.finrank_eq

theorem project_onto (inc : ∀ t, P t → Q t) (u : Space K P) :
    ∃ f : PowerSeries K, Supp Q f ∧ project P f=u := by
  classical
  let f : PowerSeries K := PowerSeries.mk (fun i => if h : P i then u ⟨i,h⟩ else 0)
  refine ⟨f,?_,?_⟩
  · intro t ht
    by_cases hp : P t
    · exact inc _ hp
    simp [f,coeff_mk,hp] at ht
  funext i
  change coeff K i.val f=u i
  simp [f,coeff_mk,i.property]

theorem project_kernel (basis : ∀ t, P t ↔ Q t ∧ ¬ R t) (hf : Supp Q f) :
    project P f=0 ↔ Supp R f := by
  constructor
  · intro eq i hi
    by_contra hn
    exact hi (congrFun eq ⟨i,(basis i).mpr ⟨hf _ hi,hn⟩⟩)
  intro hr
  funext i
  change coeff K i.val f=0
  by_contra hn
  exact ((basis _).mp i.property).2 (hr _ hn)

theorem fiber_coordinates (K : Type) [Field K] (S : TraceIndex.Semigroup) (i : ℕ) :
    (∀ u : Space K (Minimal S i), ∃ f : PowerSeries K, Actual S K i f ∧
      project (Minimal S i) f=u) ∧
    (∀ f : PowerSeries K, Actual S K i f → (project (Minimal S i) f=0 ↔
      Product (Supp (M S)) (Actual S K i) f)) := by
  rw [actual_iff, support_product (highM S) (stablePow S i)]
  refine ⟨project_onto (fun _ ht => ht.1),fun _ hf => project_kernel ?_ hf⟩
  intro t
  unfold Minimal SumSet
  apply and_congr Iff.rfl
  apply not_congr
  constructor <;> rintro ⟨x,y,hx,hy,he⟩ <;> exact ⟨_,_,hy,hx,by omega⟩

def Colon (S : TraceIndex.Semigroup) (q : ℕ) (f : PowerSeries K) :=
  ∀ g, Actual S K q g → Supp S.H (f*g)

theorem colon_eq : (Colon S q : PowerSeries K → Prop) = Supp (I S q) := by
  funext f
  apply propext
  unfold Colon
  rw [actual_iff]
  constructor
  · intro h t ht
    have hs := h 1 (supp_one.mpr (power_zero S q))
    rw [mul_one] at hs
    refine ⟨hs _ ht,?_⟩
    intro u hu
    have hg := h (X^u) (supp_X.mpr (power_of_sum hu))
    apply hg
    rw [mul_comm,coeff_X_pow_mul',if_pos (by omega : u≤t+u),Nat.add_sub_cancel]
    exact ht
  intro hf g hg
  refine supp_mul ?_ hf hg
  rintro u v hi ⟨t,s,ht,hs,rfl⟩
  rw [← Nat.add_assoc]
  exact S.add (hi.2 _ ht) hs

theorem stage_product :
    Product (Colon S q) (Actual S K i) = (Supp (Stage S q i) : PowerSeries K → Prop) := by
  have high : ∀ t, S.F<t → I S q t := fun _ ht =>
    ⟨S.conductor _ ht,fun _ _ => S.conductor _ (by omega)⟩
  rw [colon_eq,actual_iff,support_product high (stablePow S i),support_eq]
  intro t
  constructor
  · rintro ⟨u,v,hu,⟨w,k,hw,hk,ev⟩,et⟩
    rw [show t=u+w+k by omega]
    exact stage_add ⟨_,_,hu,hw,rfl⟩ hk
  rintro ⟨u,v,hu,hv,et⟩
  exact ⟨_,_,hu,power_of_sum hv,et⟩

def TraceNumerator (S : TraceIndex.Semigroup) (K : Type) [Field K] (q i : ℕ) :=
  SumModule (Product (Colon S q) (Actual S K i))
    (Product (Supp (M S)) (Product (Supp (M S)) (RingElements (overring S K))))

theorem trace_coordinates (K : Type) [Field K] (S : TraceIndex.Semigroup) (q i : ℕ) :
    (∀ u : Space K (BasisAt S q i), ∃ f, TraceNumerator S K q i f ∧
      project (BasisAt S q i) f=u) ∧
    (∀ f, TraceNumerator S K q i f → (project (BasisAt S q i) f=0 ↔
      Product (Supp (M S)) (Product (Supp (M S)) (RingElements (overring S K))) f)) := by
  unfold TraceNumerator
  rw [stage_product,show RingElements (overring S K)=Supp (Over S) from rfl,
    product_ext,product_deep,support_sum]
  refine ⟨project_onto (fun _ ht => .inl ht.1),fun _ hf => project_kernel ?_ hf⟩
  intro t
  unfold BasisAt
  exact ⟨fun h => ⟨.inl h.1,h.2⟩,fun h => ⟨h.1.resolve_right h.2,h.2⟩⟩

end TraceIndex.Series
