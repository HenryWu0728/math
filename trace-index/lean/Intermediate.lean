import Support
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.JacobsonIdeal
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}

variable {A : Subring (PowerSeries K)}

def overring (S : TraceIndex.Semigroup) (K : Type) [Field K] : Subring (PowerSeries K) where
  carrier := {f | Supp (Over S) f}
  zero_mem' := supp_zero
  add_mem' := supp_add
  neg_mem' := supp_neg
  one_mem' := supp_one.mpr (over_h S.zero)
  mul_mem' := supp_mul (fun _ _ => over_add)

theorem base_sub : ringOf S K ≤ overring S K :=
  fun _ hf => supp_mono (fun _ => over_h) hf

theorem scalar_mem (h : ringOf S K ≤ A) (t : K) : C K t ∈ A := by
  apply h
  change Supp S.H (C K t)
  intro i hi
  by_cases hz : i=0
  · rw [hz]; exact S.zero
  simp [coeff_C,hz] at hi

theorem conductor_mul (h : ringOf S K ≤ A) (hz : constantCoeff K f=0) (u : PowerSeries K) :
    f^(S.F+1)*u ∈ A := by
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr hz
  rw [mul_pow,mul_assoc]
  apply h
  change Supp S.H _
  intro i hi
  apply S.conductor
  by_contra hn
  rw [coeff_X_pow_mul',if_neg (by omega)] at hi
  exact hi rfl

/-- A finite descent using the conductor works for any intermediate subring. -/
theorem inverse_inside (h : ringOf S K ≤ A) (hf : f ∈ A) (inv : f*g=1) : g ∈ A := by
  let t := constantCoeff K g
  let u := C K t
  let w := 1-u*f
  have hu : u∈A := scalar_mem h t
  have hw : w∈A := A.sub_mem A.one_mem (A.mul_mem hu hf)
  have hz : constantCoeff K w=0 := by
    have cc := congrArg (constantCoeff K) inv
    rw [map_mul,map_one] at cc
    unfold w u t
    rw [map_sub,map_one,map_mul,constantCoeff_C,mul_comm,cc,sub_self]
  have eq : w*g=g-u := by
    unfold w
    rw [sub_mul,one_mul,mul_assoc,inv,mul_one]
  have drop : ∀ n, w^n*g ∈ A → g ∈ A := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      apply ih
      rw [pow_succ,mul_assoc,eq,mul_sub] at hn
      simpa only [sub_add_cancel] using A.add_mem hn (A.mul_mem (A.pow_mem hw n) hu)
  exact drop (S.F+1) (conductor_mul h hz g)

theorem unit_iff (h : ringOf S K ≤ A) (x : A) :
    IsUnit x ↔ constantCoeff K x.val ≠ 0 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,eq⟩
    have e := congrArg (fun z : A => constantCoeff K z.val) eq
    change constantCoeff K (x.val*y.val)=constantCoeff K 1 at e
    rw [map_mul,map_one] at e
    intro hz
    rw [hz,zero_mul] at e
    exact zero_ne_one e
  intro ne
  have inv := PowerSeries.mul_inv_cancel x.val ne
  exact ⟨⟨_,inverse_inside h x.property inv⟩,Subtype.ext inv⟩

theorem jacobson_iff (h : ringOf S K ≤ A) (x : A) :
    x ∈ Ideal.jacobson (⊥ : Ideal A) ↔ constantCoeff K x.val = 0 := by
  rw [Ideal.mem_jacobson_bot]
  constructor
  · intro hx
    by_contra nz
    let y : A := ⟨_,scalar_mem h (-(constantCoeff K x.val)⁻¹)⟩
    have bad := (unit_iff h _).mp (hx y)
    apply bad
    change constantCoeff K (x.val*C K (-(constantCoeff K x.val)⁻¹)+1)=0
    rw [map_add,map_mul,constantCoeff_C,map_one,mul_neg,mul_inv_cancel₀ nz,neg_add_cancel]
  intro hz y
  apply (unit_iff h _).mpr
  change constantCoeff K (x.val*y.val+1)≠0
  rw [map_add,map_mul,map_one,hz,zero_mul,zero_add]
  exact one_ne_zero

def Jac (A : Subring (PowerSeries K)) (f : PowerSeries K) :=
  ∃ hf : f ∈ A, (⟨f,hf⟩ : A) ∈ Ideal.jacobson (⊥ : Ideal A)

theorem jac_support :
    Jac (overring S K) = Supp (Rad S) := by
  funext f
  apply propext
  constructor
  · rintro ⟨hf,hj⟩
    have hz : constantCoeff K f=0 := (jacobson_iff base_sub _).mp hj
    intro i hi
    refine ⟨(show Supp (Over S) f from hf) i hi,?_⟩
    by_cases h : i=0
    · rw [h,coeff_zero_eq_constantCoeff_apply,hz] at hi
      exact False.elim (hi rfl)
    omega
  intro hf
  have h : f∈overring S K := supp_mono (fun _ hh => hh.1) hf
  refine ⟨h,(jacobson_iff base_sub _).mpr ?_⟩
  change constantCoeff K f=0
  rw [← coeff_zero_eq_constantCoeff_apply]
  by_contra hn
  exact Nat.lt_irrefl _ (hf 0 hn).2

end TraceIndex.Series
