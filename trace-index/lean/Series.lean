import Main
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Module.Submodule.Basic

open PowerSeries
namespace TraceIndex.Series

variable {K : Type} [Field K] {S : TraceIndex.Semigroup}
variable {P Q U : ℕ → Prop} {f g : PowerSeries K} {i j n x : ℕ}

def Supp (P : ℕ → Prop) (f : PowerSeries K) : Prop :=
  ∀ n, coeff K n f ≠ 0 → P n

theorem supp_mono (h : ∀ i, P i → Q i) (hf : Supp P f) : Supp Q f :=
  fun i hi => h i (hf i hi)

theorem supp_zero : Supp P (0 : PowerSeries K) := by
  intro i h; simp at h

theorem supp_add (hf : Supp P f) (hg : Supp P g) : Supp P (f+g) := by
  intro i hi
  by_cases h : coeff K i f = 0
  · exact hg i (by simpa [h] using hi)
  exact hf i h

theorem supp_neg (hf : Supp P f) : Supp P (-f) := by
  intro i hi
  exact hf i (by simpa using hi)

theorem supp_X : Supp P ((X : PowerSeries K)^i) ↔ P i := by
  constructor
  · exact fun h => h i (by simp)
  intro h j hj
  by_cases e : j=i
  · rwa [e]
  simp [coeff_X_pow,e] at hj

theorem supp_one : Supp P (1 : PowerSeries K) ↔ P 0 := by
  simpa only [pow_zero] using (supp_X (P := P) (K := K) (i := 0))

theorem supp_mul (h : ∀ i j, P i → Q j → U (i+j))
    (hf : Supp P f) (hg : Supp Q g) : Supp U (f*g) := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨i,j⟩,hij,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have eq : i+j=n := Finset.mem_antidiagonal.mp hij
  rw [← eq]
  exact h i j (hf i (left_ne_zero_of_mul hne)) (hg j (right_ne_zero_of_mul hne))

def ringOf (S : TraceIndex.Semigroup) (K : Type) [Field K] : Subring (PowerSeries K) where
  carrier := {f | Supp S.H f}
  zero_mem' := supp_zero
  add_mem' := supp_add
  neg_mem' := supp_neg
  one_mem' := supp_one.mpr S.zero
  mul_mem' := supp_mul (fun _ _ => S.add)

def Stable (S : TraceIndex.Semigroup) (P : ℕ → Prop) :=
  ∀ i j, S.H i → P j → P (i+j)

def moduleOf (K : Type) [Field K] (h : Stable S P) :
    Submodule (ringOf S K) (PowerSeries K) where
  carrier := {f | Supp P f}
  zero_mem' := supp_zero
  add_mem' := supp_add
  smul_mem' := fun r _ hf => supp_mul h r.property hf

theorem stableM (S : TraceIndex.Semigroup) : Stable S (M S) :=
  fun _ _ hi hj => ⟨S.add hi hj.1, Nat.add_pos_right _ hj.2⟩

theorem stablePow (S : TraceIndex.Semigroup) (j : ℕ) : Stable S (Power S j) := by
  intro i t hi ht
  rw [Nat.add_comm]; exact power_add ht hi

def maximal (S : TraceIndex.Semigroup) (K : Type) [Field K] := moduleOf K (stableM S)
def canonicalPower (S : TraceIndex.Semigroup) (K : Type) [Field K] (j : ℕ) :=
  moduleOf K (stablePow S j)


/-- Split a series over finitely many translates, assigning each term to
one available translate. No infinite additive closure is assumed. -/
theorem decompose {Goal : PowerSeries K → Prop} (h0 : Goal 0)
    (hadd : ∀ f g, Goal f → Goal g → Goal (f+g))
    (piece : ∀ t, P t → ∀ g, Supp Q g → Goal (X^t*g))
    (h : ∀ i, coeff K i f ≠ 0 → ∃ t u, t < n ∧ P t ∧ Q u ∧ i=t+u) : Goal f := by
  classical
  induction n generalizing f with
  | zero =>
    have hf : f=0 := by
      apply PowerSeries.ext
      intro i
      rw [map_zero]
      by_contra hne
      obtain ⟨_,_,hh,_⟩ := h i hne
      omega
    rwa [hf]
  | succ n ih =>
    by_cases hp : P n
    · let g : PowerSeries K := PowerSeries.mk (fun i => if Q i then coeff K (i+n) f else 0)
      have hg : Supp Q g := by
        intro i hi
        by_contra hq
        simp [g,coeff_mk,hq] at hi
      have hp' := piece n hp g hg
      have hr : Goal (f-X^n*g) := by
        apply ih
        intro i hi
        rw [map_sub,coeff_X_pow_mul'] at hi
        have hne : coeff K i f ≠ 0 := by
          intro hz
          by_cases le : n ≤ i
          · simp [le,g,coeff_mk,Nat.sub_add_cancel le,hz] at hi
          simp [le,hz] at hi
        obtain ⟨t,u,lt,ht,hu,he⟩ := h i hne
        have ne : t ≠ n := by
          rintro rfl
          have le : t ≤ i := by omega
          simp [g,coeff_mk,le,show i-t=u by omega,hu,show u+t=i by omega] at hi
        exact ⟨t,u,by omega,ht,hu,he⟩
      simpa only [sub_add_cancel] using hadd _ _ hr hp'
    apply ih
    intro i hi
    obtain ⟨t,u,lt,ht,hu,he⟩ := h i hi
    exact ⟨t,u,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => hp (e ▸ ht)),ht,hu,he⟩

theorem sum_bound (h : SumB S j x) : x ≤ j*S.F := by
  induction h with
  | nil => simp
  | cons hb _ ih =>
    obtain ⟨_,_,he⟩ := hb
    rw [Nat.succ_mul]; omega

inductive Product (A B : PowerSeries K → Prop) : PowerSeries K → Prop
  | zero : Product A B 0
  | term {f g} : A f → B g → Product A B (f*g)
  | add {f g} : Product A B f → Product A B g → Product A B (f+g)

/-- Multiplication of modules is the set of finite sums of products. -/
theorem pow_product :
    Product (Supp (Power S i)) (Supp (Power S j)) f ↔ Supp (Power S (i+j)) f := by
  constructor
  · intro h
    induction h with
    | zero => exact supp_zero
    | term hf hg => exact supp_mul (fun _ _ => power_product) hf hg
    | add _ _ ih ik => exact supp_add ih ik
  intro h
  apply decompose (P := SumB S i) (Q := Power S j) (n := i*S.F+1)
    Product.zero (fun _ _ => Product.add)
  · exact fun _ ht _ hg => Product.term (supp_X.mpr (power_of_sum ht)) hg
  intro n hn
  obtain ⟨s,k,hs,hk,he⟩ := h _ hn
  obtain ⟨u,v,hu,hv,es⟩ := splitSum hs (show i ≤ i+j by omega)
  rw [show i+j-i=j by omega] at hv
  exact ⟨u,v+k,Nat.lt_succ_of_le (sum_bound hu),hu,⟨_,_,hv,hk,rfl⟩,by omega⟩

theorem pow_zero_iff : Supp (Power S 0) f ↔ Supp S.H f := by
  constructor
  · intro h n hn
    obtain ⟨s,k,hs,hk,he⟩ := h n hn
    cases hs
    rwa [he,zero_add]
  exact fun h n hn => ⟨0,n,.nil,h n hn,(zero_add _).symm⟩

set_option synthInstance.maxHeartbeats 1000000 in
theorem mul_by_map (hA : Stable S P) (hB : Stable S Q) (unit : P 0)
    (φ : moduleOf K hA →ₗ[ringOf S K] moduleOf K hB)
    (u : moduleOf K hA) :
    (φ u).val = u.val * (φ ⟨1,supp_one.mpr unit⟩).val := by
  let c := (X : PowerSeries K)^(S.F+1)
  have hc : Supp S.H c := supp_X.mpr (S.conductor _ (by omega))
  have hu : Supp S.H (c*u.val) := by
    refine supp_mul (U := S.H) (f := c) (g := u.val) (P := fun i => i=S.F+1) (Q := P) ?_ (supp_X.mpr rfl) u.property
    intro i j hi _
    apply S.conductor
    omega
  let one : moduleOf K hA := ⟨1,supp_one.mpr unit⟩
  let r : ringOf S K := ⟨c,hc⟩
  let s : ringOf S K := ⟨c*u.val,hu⟩
  have eq : r • u = s • one := by
    apply Subtype.ext
    change c*u.val=c*u.val*1
    rw [mul_one]
  have e := congrArg φ eq
  rw [map_smul,map_smul] at e
  have ee := congrArg Subtype.val e
  change c*(φ u).val=c*u.val*(φ one).val at ee
  rw [mul_assoc] at ee
  exact mul_left_cancel₀ (show c ≠ 0 from pow_ne_zero _ X_ne_zero) ee

end TraceIndex.Series
