import Maps
open PowerSeries
namespace TraceIndex.Series
set_option synthInstance.maxHeartbeats 1000000
variable {K : Type} [Field K] {S : TraceIndex.Semigroup}
variable {P Q : ℕ → Prop} {f g : PowerSeries K} {i j n x e q : ℕ}

theorem order_support (hf : Supp P f) (hne : f ≠ 0) :
    ∃ i, P i ∧ order f = i := by
  obtain ⟨i,hi⟩ := exists_coeff_ne_zero_iff_ne_zero.mpr hne
  obtain ⟨t,ht,hmin⟩ := least (P := fun k => coeff K k f ≠ 0) hi
  exact ⟨t,hf _ ht,order_eq_nat.mpr ⟨ht,fun j hj =>
    Classical.byContradiction (fun ne => Nat.not_le_of_gt hj (hmin _ ne))⟩⟩

/-- Literal translation as equality of sets of series. -/
def ShiftEq (S : TraceIndex.Semigroup) (K : Type) [Field K] (j e : ℕ) :=
  ∀ f : PowerSeries K, f ∈ maximal S K ↔
    ∃ u : PowerSeries K, u ∈ canonicalPower S K j ∧ f=u*X^e

theorem shift_of_translation (ht : Translate S j e) : ShiftEq S K j e := by
  intro f
  constructor
  · intro hf
    let u : PowerSeries K := PowerSeries.mk (fun i => coeff K (i+e) f)
    have hu : Supp (Power S j) u := by
      intro i hi
      obtain ⟨t,tt,et⟩ := (ht (i+e)).mp ((show Supp (M S) f from hf) _
        (by simpa [u,coeff_mk] using hi))
      rwa [show i=t by omega]
    refine ⟨u,hu,?_⟩
    apply PowerSeries.ext
    intro i
    rw [mul_comm,coeff_X_pow_mul']
    by_cases h : e ≤ i
    · simp [h,u,coeff_mk,Nat.sub_add_cancel h]
    rw [if_neg h]
    by_contra hn
    exact h ((translate_least ht).2 i ((show Supp (M S) f from hf) i hn))
  rintro ⟨u,hu,rfl⟩
  refine supp_mul (P := Power S j) (Q := fun i => i=e) (U := M S)
    ?_ (show Supp (Power S j) u from hu) (supp_X.mpr rfl)
  intro i k hi hk
  exact (ht _).mpr ⟨i,hi,by omega⟩

def Iso (S : TraceIndex.Semigroup) (K : Type) [Field K] (j : ℕ) :=
  Nonempty (canonicalPower S K j ≃ₗ[ringOf S K] maximal S K)

theorem iso_of_shift (ht : ShiftEq S K j e) : Iso S K j := by
  let φ := multMap (stablePow S j) (stableM S) ((X : PowerSeries K)^e)
    (fun f hf => (ht _).mpr ⟨f,hf,rfl⟩)
  refine ⟨LinearEquiv.ofBijective φ ⟨?_,?_⟩⟩
  · intro u v h
    apply Subtype.ext
    exact mul_right_cancel₀ (show (X : PowerSeries K)^e ≠ 0 from pow_ne_zero _ X_ne_zero)
      (congrArg Subtype.val h)
  intro v
  obtain ⟨u,hu,eq⟩ := (ht _).mp v.property
  exact ⟨⟨u,hu⟩,Subtype.ext eq.symm⟩

theorem translate_of_iso (hi : Iso S K j) : ∃ e, Translate S j e := by
  obtain ⟨φ⟩ := hi
  let one : moduleOf K (stablePow S j) := ⟨1,supp_one.mpr (power_zero S j)⟩
  let w := (φ one).val
  have equation : ∀ u, (φ u).val=u.val*w :=
    mul_by_map (stablePow S j) (stableM S) (power_zero S j) φ.toLinearMap
  have ne : w ≠ 0 := by
    intro hz
    have ho : φ one = 0 := Subtype.ext hz
    have hh : one = 0 := φ.injective (ho.trans (map_zero φ).symm)
    exact one_ne_zero (show (1 : PowerSeries K)=0 from congrArg Subtype.val hh)
  obtain ⟨e,_,eo⟩ := order_support (P := M S) (f := w) (φ one).property ne
  refine ⟨e,?_⟩
  intro i
  constructor
  · intro hm
    let v : maximal S K := ⟨X^i,supp_X.mpr hm⟩
    obtain ⟨u,hu⟩ := φ.surjective v
    have ev : (X : PowerSeries K)^i=u.val*w :=
      (congrArg Subtype.val hu.symm).trans (equation u)
    have nz : u.val ≠ 0 := by
      intro h
      rw [h,zero_mul] at ev
      exact pow_ne_zero _ X_ne_zero ev
    obtain ⟨t,ht,et⟩ := order_support (P := Power S j) u.property nz
    have eq := congrArg order ev
    rw [order_X_pow,order_mul,et,eo,← Nat.cast_add,PartENat.natCast_inj] at eq
    exact ⟨t,ht,by omega⟩
  rintro ⟨t,ht,rfl⟩
  let u : canonicalPower S K j := ⟨X^t,supp_X.mpr ht⟩
  have eq := equation u
  change (φ u).val = X^t*w at eq
  have ord : order (φ u).val = ↑(e+t) := by
    rw [eq,order_mul,order_X_pow,eo,Nat.cast_add,add_comm]
  exact (show Supp (M S) (φ u).val from (φ u).property) _ (order_eq_nat.mp ord).1

theorem ring_main (idx : TraceIndexAt S K q) (hq : 2 ≤ q)
    {G : List ℕ} (hG : Atoms S G) (hv : G.length = q+2)
    (he : LeastPos S e) :
    ∃ r, Count (B S) r ∧ (r=2 ∨ r=3) ∧
      (r=3 ↔ Iso S K q) ∧ (Iso S K q ↔ ShiftEq S K q e) ∧
      ∀ j, 1 ≤ j → j ≤ q → Count (Minimal S j) (j+r-1) := by
  obtain ⟨r,hr,h23,ht,htr,hc⟩ := numerical_main (index_bridge.mp idx) hq hG hv
  have forward : r=3 → ShiftEq S K q e :=
    fun h => shift_of_translation ((htr e he).mp h)
  have back : Iso S K q → r=3 := fun h => ht.mpr (translate_of_iso h)
  exact ⟨r,hr,h23,⟨fun h => iso_of_shift (forward h),back⟩,
    ⟨fun h => forward (back h),iso_of_shift⟩,hc⟩
end TraceIndex.Series
