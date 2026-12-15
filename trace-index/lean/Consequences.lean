import RingClassification
import Fiber
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {q v r j e : Nat}

/-- Even an abstract isomorphism must shift all orders by the multiplicity. -/
theorem iso_translate (he : LeastPos S e) : Iso S K j ↔ Translate S j e := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := translate_of_iso h
    have hm := translate_least hz
    rwa [Nat.le_antisymm (he.2 _ hm.1) (hm.2 _ he.1)]
  exact fun h => iso_of_shift (shift_of_translation h)

theorem corollary_5_2 (hq : 2 ≤ q) (hv : Mu S K (M S) (q+2)) (he : LeastPos S e) :
    Iso S K q ↔ (TraceIndexAt S K q ∧ Count (B S) 3) ∨
      (q+2=e ∧ ClosedOffsets S ∧ ∃ z, B S z ∧ 0<z) := by
  obtain ⟨A,hn,ha,hm⟩ := (embedding_dimension K S _).mp hv
  rw [iso_translate he,index_bridge,translation_criterion he (G:=A) ⟨hn,hm⟩ hq ha,ha]

theorem ring_multiplicity (hq : 2 ≤ q) (hv : Mu S K (M S) v)
    (he : LeastPos S e) (idx : TraceIndexAt S K q) : v+2 ≤ e := by
  obtain ⟨A,hn,ha,hm⟩ := (embedding_dimension K S _).mp hv
  rw [← ha]
  exact multiplicity_bound he (index_bridge.mp idx) hq (G:=A) ⟨hn,hm⟩

theorem ring_boundary (hq : 2 ≤ q) (hv : Mu S K (M S) v)
    (he : LeastPos S e) (idx : TraceIndexAt S K q) (small : e=v+2)
    (hr : Count (B S) r) :
    FirstStable S (q+2) ∧
    (∀ j, 1≤j → Mu S K (Power S j) (r-1+min j (q+2))) ∧
    r+q ≤ v+1 ∧ (r+q=v+1 ↔ Iso S K q) ∧
    (Iso S K q ↔ ShiftEq S K q e) ∧ (Iso S K q ↔ Principal S e) := by
  obtain ⟨A,hn,ha,hm⟩ := (embedding_dimension K S _).mp hv
  subst v
  obtain ⟨hs,count,le,ht,hpr⟩ := theorem_7_1 he (index_bridge.mp idx) hq
    (G:=A) ⟨hn,hm⟩ small hr
  exact ⟨hs,fun _ hj => mu_of_count K (count _ hj),le,ht.trans (iso_translate he).symm,
    ⟨fun h => shift_of_translation ((iso_translate he).mp h),iso_of_shift⟩,
    (iso_translate he).trans hpr⟩

/-- Ordinary products from the degree-one module. -/
def Actual (S : TraceIndex.Semigroup) (K : Type) [Field K] :
    Nat → PowerSeries K → Prop
  | 0 => Supp S.H
  | n+1 => Product (Actual S K n) (Supp (Power S 1))

theorem actual_iff (S : TraceIndex.Semigroup) (K : Type) [Field K] (j : Nat) :
    Actual S K j = Supp (Power S j) := by
  induction j with
  | zero => exact funext fun _ => propext pow_zero_iff.symm
  | succ j ih =>
    rw [Actual,ih]
    exact funext fun _ => propext pow_product

theorem series_stable (S : TraceIndex.Semigroup) (K : Type) [Field K] :
    FirstStable S r ↔ ∀ j, (Actual S K j = Supp (Over S)) ↔ r ≤ j := by
  unfold FirstStable
  constructor
  · intro h j
    rw [actual_iff,← h j]
    constructor
    · intro eq x
      have hx := congrFun eq ((PowerSeries.X : PowerSeries K)^x)
      exact (supp_X (K:=K) (P:=Over S)).symm.trans ((iff_of_eq hx.symm).trans supp_X)
    intro all
    have eq : Power S j=Over S := funext fun x => propext (all x).symm
    rw [eq]
  intro h j
  rw [← h j,actual_iff]
  constructor
  · intro all
    have eq : Power S j=Over S := funext fun x => propext (all x).symm
    rw [eq]
  intro eq x
  have hx := congrFun eq ((PowerSeries.X : PowerSeries K)^x)
  exact (supp_X (K:=K) (P:=Over S)).symm.trans ((iff_of_eq hx.symm).trans supp_X)
end TraceIndex.Series
