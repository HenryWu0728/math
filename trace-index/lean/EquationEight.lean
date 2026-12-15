import Normalization
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}


def RingElements (A : Subring (PowerSeries K)) (f : PowerSeries K) := f∈A

def jacPower (A : Subring (PowerSeries K)) : ℕ → PowerSeries K → Prop
  | 0 => RingElements A
  | n+1 => Product (Jac A) (jacPower A n)

theorem jac_power_eq (v : ℕ) :
    jacPower (overring S K) v = Supp (RadLayer S v) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [jacPower,jac_support,ih,RadLayer]
    exact support_product (fun t ht => ⟨over_h (S.conductor t ht),by omega⟩) (stableRadLayer S v)

/-- Equation (8) for an intermediate ring A. Products are finite sums
of products of series and the generator w is arbitrary. -/
def EquationEight (S : TraceIndex.Semigroup) (A : Subring (PowerSeries K)) (v : ℕ) :=
  let m : PowerSeries K → Prop := Supp (M S)
  let J := Product m (RingElements A)
  (∃ w, ∀ f, J f ↔ ∃ u, u∈A ∧ f=u*w) ∧
    J = SumModule m (SumModule (Product m J) (Product m (jacPower A v)))

theorem equation_eight_iff (K : Type) [Field K] (he : LeastPos S e) (hv : 1≤v) :
    EquationEight S (overring S K) v ↔ Principal S e ∧ Surj S e v := by
  unfold EquationEight
  dsimp only
  rw [show RingElements (overring S K) = Supp (Over S) from rfl,product_ext,
    product_deep,jac_power_eq,support_product (highM S) (stableRadLayer S v),
    support_sum,support_sum,support_eq]
  have p := principal_iff (K:=K) he
  constructor
  · rintro ⟨a,b⟩
    have pr := p.mp a
    exact ⟨pr,(lift_equation he pr hv).mp b⟩
  rintro ⟨pr,c⟩
  exact ⟨p.mpr pr,(lift_equation he pr hv).mpr c⟩

theorem type_positive {r : ℕ} (hr : Count (B S) r) (gt : 2≤r) :
    ∃ t, B S t ∧ 0<t := by
  apply Classical.byContradiction
  intro hn
  have eq : Count (B S) 1 := by
    refine ⟨[0],by simp,rfl,?_⟩
    intro t
    simp only [List.mem_singleton]
    exact ⟨fun h => h.symm ▸ zero_B S,fun h => by
      by_cases p : 0<t
      · exact False.elim (hn ⟨t,h,p⟩)
      omega⟩
  have := count_unique hr eq
  omega

theorem ring_test {r : ℕ} (he : LeastPos S e) (hv : Mu S K (M S) v) (gt : v<e)
    (hr : Count (B S) r) (ht : 2≤r) :
    EquationEight S (overring S K) v ↔ ∃ d, 0<d ∧ Arithmetic S e d v := by
  obtain ⟨G,nd,lg,mg⟩ := (embedding_dimension K S v).mp hv
  have hg : Atoms S G := ⟨nd,mg⟩
  have atE : Atom S e := by
    refine ⟨he.1,?_⟩
    intro u w hu hw
    have := he.2 _ hu
    have := hw.2
    omega
  have len : 1≤v := by
    have h := shorter (A:=[e]) (B:=G) (by simp) (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst x; exact (mg e).mpr atE)
    rw [List.length_singleton] at h
    omega
  rw [equation_eight_iff K he len,← lg]
  exact TraceIndex.theorem_8_1 he hg (by omega) (type_positive hr ht)

/-- Theorem 8.1 including every power-series rescaling containing 1. -/
theorem theorem_8_1 {α : PowerSeries K} {r : ℕ}
    (one : rescaleModule S α 1) (he : LeastPos S e) (hv : Mu S K (M S) v) (gt : v<e)
    (hr : Count (B S) r) (ht : 2≤r) :
    EquationEight S (adjoinModule S (rescaleModule S α)) v ↔
      ∃ d, 0<d ∧ Arithmetic S e d v := by
  rw [normalization one]
  exact ring_test he hv gt hr ht

end TraceIndex.Series
