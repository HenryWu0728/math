import Presentation
import Mathlib.RingTheory.Ideal.QuotientOperations
namespace TraceIndex
namespace Cone
variable {S : TraceIndex.Semigroup} {K : Type} [Field K] {s : Shape}
  {q a d b : ℕ} {m n k : Mon}
open PowerSeries Series
variable {i j v : ℕ} {f g : PowerSeries (PowerSeries K)}


/-- Finite degree in the outer variable. The inner series may be infinite. -/
def Bounded (f : PowerSeries (PowerSeries K)) :=
  ∃ n, ∀ i : ℕ, n≤i → coeff (PowerSeries K) i f=0

def Supported (S : TraceIndex.Semigroup) (f : PowerSeries (PowerSeries K)) :=
  ∀ i, Supp (Power S i) (coeff (PowerSeries K) i f)

def Redundant (S : TraceIndex.Semigroup) (i x : ℕ) :=
  SumSet (M S) (Power S i) x

def Vanishes (S : TraceIndex.Semigroup) (f : PowerSeries (PowerSeries K)) :=
  ∀ i, Supp (Redundant S i) (coeff (PowerSeries K) i f)

theorem bounded_mul (hf : Bounded f) (hg : Bounded g) : Bounded (f*g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,?_⟩
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨u,v⟩ h
  have e : u+v=i := Finset.mem_antidiagonal.mp h
  by_cases hu : a≤u
  · rw [ha _ hu,zero_mul]
  rw [hb v (by omega),mul_zero]

theorem graded_product {P Q R : ℕ → ℕ → Prop}
    (law : ∀ i j x y, P i x → Q j y → R (i+j) (x+y))
    (hf : ∀ i, Supp (P i) (coeff (PowerSeries K) i f))
    (hg : ∀ i, Supp (Q i) (coeff (PowerSeries K) i g)) :
    ∀ i, Supp (R i) (coeff (PowerSeries K) i (f*g)) := by
  intro i t ht
  rw [coeff_mul,map_sum] at ht
  obtain ⟨⟨a,b⟩,hab,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have e : a+b=i := Finset.mem_antidiagonal.mp hab
  rw [← e]
  exact supp_mul (law a b) (hf a) (hg b) t hne

def rees (S : TraceIndex.Semigroup) (K : Type) [Field K] :
    Subring (PowerSeries (PowerSeries K)) where
  carrier := {f | Bounded f ∧ Supported S f}
  zero_mem' := by
    refine ⟨⟨0,by simp⟩,?_⟩
    intro i; rw [map_zero]; exact supp_zero
  add_mem' := by
    rintro f g ⟨⟨a,ha⟩,hf⟩ ⟨⟨b,hb⟩,hg⟩
    refine ⟨⟨a+b,?_⟩,?_⟩
    · intro i hi
      rw [map_add,ha _ (by omega),hb _ (by omega),zero_add]
    intro i
    rw [map_add]
    exact supp_add (hf i) (hg i)
  neg_mem' := by
    rintro f ⟨⟨n,hn⟩,hf⟩
    refine ⟨⟨n,?_⟩,?_⟩
    · intro i hi; rw [map_neg,hn _ hi,neg_zero]
    intro i; rw [map_neg]; exact supp_neg (hf i)
  one_mem' := by
    refine ⟨⟨1,?_⟩,?_⟩
    · intro i hi; rw [coeff_one,if_neg (by omega)]
    intro i
    rw [coeff_one]
    split
    · exact supp_one.mpr (power_zero S i)
    exact supp_zero
  mul_mem' := fun hf hg => ⟨bounded_mul hf.1 hg.1,graded_product
    (P:=Power S) (Q:=Power S) (R:=Power S) (fun _ _ _ _ => power_product) hf.2 hg.2⟩

def fiberIdeal (S : TraceIndex.Semigroup) (K : Type) [Field K] : Ideal (rees S K) where
  carrier := {f | Vanishes S f.val}
  zero_mem' := by
    intro i
    change Supp _ (coeff (PowerSeries K) i 0)
    rw [map_zero]; exact supp_zero
  add_mem' := by
    intro f g hf hg i
    change Supp _ (coeff (PowerSeries K) i (f.val+g.val))
    rw [map_add]; exact supp_add (hf i) (hg i)
  smul_mem' := by
    intro f g hg
    change Vanishes S (f.val*g.val)
    refine graded_product (P:=Power S) (Q:=Redundant S) (R:=Redundant S)
      ?_ f.property.2 hg
    rintro i j x y hx ⟨u,v,hu,hv,ey⟩
    exact ⟨u,x+v,hu,power_product hx hv,by omega⟩

abbrev FiberCone (S : TraceIndex.Semigroup) (K : Type) [Field K] :=
  (rees S K) ⧸ fiberIdeal S K

theorem fiberIdeal_iff (u : rees S K) :
    u∈fiberIdeal S K ↔ ∀ i, Product (Supp (M S)) (Actual S K i)
      (coeff (PowerSeries K) i u.val) := by
  simp only [actual_iff,support_product (highM S) (stablePow S _)]
  exact Iff.rfl

theorem quotient_zero (u : rees S K) :
    Ideal.Quotient.mk (fiberIdeal S K) u=0 ↔
    ∀ i x, Minimal S i x → coeff K x (coeff (PowerSeries K) i u.val)=0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem,fiberIdeal_iff]
  have h : ∀ i, Actual S K i (coeff (PowerSeries K) i u.val) :=
    fun i => by rw [actual_iff]; exact u.property.2 i
  constructor
  · intro a i x hx
    exact congrFun (((fiber_coordinates K S i).2 _ (h i)).mpr (a i)) ⟨x,hx⟩
  intro a i
  apply ((fiber_coordinates K S i).2 _ (h i)).mp
  funext x
  exact a i _ x.property

end Cone
end TraceIndex
