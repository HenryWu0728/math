import Removing
import Certificates
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}

variable {a b d w u : ℕ}

/-- The numerator m ∩ m²S as an intersection of series modules. -/
def Intersection (S : TraceIndex.Semigroup) (K : Type) [Field K] (f : PowerSeries K) :=
  Supp (M S) f ∧ Product (Supp (M S)) (Product (Supp (M S)) (RingElements (overring S K))) f

def Lost (S : TraceIndex.Semigroup) (x : ℕ) := Atom S x ∧ Deep S x

theorem intersection_eq :
    Intersection S K=Supp (fun t => M S t ∧ Deep S t) := by
  funext f
  unfold Intersection
  rw [show RingElements (overring S K)=Supp (Over S) from rfl,product_ext,product_deep]
  exact propext ⟨fun h t ht => ⟨h.1 _ ht,h.2 _ ht⟩,
    fun h => ⟨fun _ ht => (h _ ht).1,fun _ ht => (h _ ht).2⟩⟩

theorem loss_coordinates (S : TraceIndex.Semigroup) (K : Type) [Field K] :
    (∀ u : Space K (Lost S), ∃ f, Intersection S K f ∧ project (Lost S) f=u) ∧
    (∀ f, Intersection S K f → (project (Lost S) f=0 ↔
      Product (Supp (M S)) (Supp (M S)) f)) := by
  rw [intersection_eq,support_product (highM S) (stableM S)]
  refine ⟨project_onto (fun _ h => ⟨h.1.1,h.2⟩),fun _ h => project_kernel ?_ h⟩
  intro t
  constructor
  · rintro ⟨⟨m,hn⟩,h⟩
    exact ⟨⟨m,h⟩,fun ⟨x,y,hx,hy,eq⟩ => hn _ _ hx hy eq⟩
  rintro ⟨⟨hm,hd⟩,hn⟩
  exact ⟨⟨hm,fun x y hx hy eq => hn ⟨_,_,hx,hy,eq⟩⟩,hd⟩

theorem intersection_square (S : TraceIndex.Semigroup) (K : Type) [Field K] :
    Intersection S K=Product (Supp (M S)) (Supp (M S)) ↔
      ∀ x, Atom S x → ¬Deep S x := by
  rw [intersection_eq,support_product (highM S) (stableM S),support_eq]
  constructor
  · intro e t ht hd
    obtain ⟨x,y,hx,hy,eq⟩ := (e t).mp ⟨ht.1,hd⟩
    exact ht.2 _ _ hx hy eq
  intro h t
  constructor
  · rintro ⟨hm,hd⟩
    apply Classical.byContradiction
    intro no
    exact h t ⟨hm,fun x y hx hy eq => no ⟨x,y,hx,hy,eq⟩⟩ hd
  rintro ⟨x,y,hx,hy,eq⟩
  exact ⟨by rw [eq]; exact ⟨S.add hx.1 hy.1,by have := hx.2; omega⟩,
    ⟨x,y,0,0,hx,hy,.nil,eq⟩⟩

theorem corollary_4_4_ring (K : Type) [Field K] (law : TraceLaw S q a b d w u) (i : ℕ) :
    Module.finrank K (Space K (BasisAt S q i))=min (i+1) w+u ∧
    Module.finrank K (Space K (Lost S))=1-u ∧
    (Product (Colon S q) (Actual S K i) =
      Product (Supp (M S)) (RingElements (overring S K)) ↔ w-1≤i) :=
  ⟨trace_dimension K law i,coordinate_dim K law.loss,ring_saturation K law i⟩

theorem type_three_regular (K : Type) [Field K] (hq : 2≤q)
    (h : Classified3 S q) (he : LeastPos S e) :
    (Function.Injective (fun p : Cone.FiberCone S K => Cone.fiberX S K*p) ↔
      Intersection S K=Product (Supp (M S)) (Supp (M S))) ∧
    (Intersection S K=Product (Supp (M S)) (Supp (M S)) ↔ FirstStable S (e-2)) := by
  rw [Cone.X_regular_iff,intersection_square]
  exact fiber_equivalences hq h he

theorem boundary_filtrations (hq : 2≤q) (hv : Mu S K (M S) v)
    (he : LeastPos S e) (idx : TraceIndexAt S K q) (small : e=v+2) :
    (∀ i, Module.finrank K (Space K (BasisAt S q i))=v-q+min i (q+2)) ∧
    Function.Injective (fun p : Cone.FiberCone S K => Cone.fiberX S K*p) ∧
    Intersection S K=Product (Supp (M S)) (Supp (M S)) := by
  obtain ⟨G,nd,lg,mem⟩ := (embedding_dimension K S v).mp hv
  subst v
  have hg : Atoms S G := ⟨nd,mem⟩
  obtain ⟨f,d,E⟩ := edge_exists he (index_bridge.mp idx) hq hg small
  refine ⟨boundary_dimension K E hg,Cone.X_boundary K E,?_⟩
  rw [intersection_square]
  intro x ha hd
  obtain ⟨u,v,hu,hv,eq⟩ := E.deep.mp hd
  exact ha.2 _ _ hu hv eq

end TraceIndex.Series
