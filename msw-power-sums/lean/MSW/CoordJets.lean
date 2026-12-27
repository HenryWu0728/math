module

public import MSW.Chart
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Counting two-variable jets

In degrees below a+b−1, equations of orders a and b cost at most
the numbers of monomials in degrees below b−1 and a−1, respectively.
Apply rank-nullity to the evaluation map on that finite jet space.
-/
noncomputable section
namespace MSW.Coord
open MvPolynomial Module

abbrev P := MvPolynomial Bool ℂ

abbrev vars := idealOfVars Bool ℂ

private abbrev Ix (n : ℕ) := Σ i : Fin n, Fin (i.val + 1)

private theorem count (n : ℕ) : Fintype.card (Ix n) * 2 = n * (n+1) := by
  simp only [Ix, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1), Finset.sum_add_distrib, Nat.add_mul,
      Finset.sum_range_id_mul_two]
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one]; ring

private def idx {n : ℕ} (i : Ix n) : Bool →₀ ℕ :=
  Finsupp.single true i.2.val + Finsupp.single false (i.1.val - i.2.val)

private theorem deg {n : ℕ} (i : Ix n) : Finsupp.degree (idx i) = i.1.val := by
  rw [idx,map_add,Finsupp.degree_single,Finsupp.degree_single]
  omega

private theorem inj {n : ℕ} : Function.Injective (@idx n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have hd := congrArg Finsupp.degree h
  rw [deg,deg] at hd
  have e : i=k := Fin.ext hd
  subst k
  have h1 := DFunLike.congr_fun h true
  simp [idx] at h1
  have e : j=l := Fin.ext h1
  subst l
  rfl

private def jets (n : ℕ) : P →ₗ[ℂ] (Ix n → ℂ) :=
  LinearMap.pi fun i => lcoeff ℂ (idx i)

private def poly (n : ℕ) : (Ix n → ℂ) →ₗ[ℂ] P where
  toFun u := ∑ i, monomial (idx i) (u i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp only [RingHom.id_apply,Pi.smul_apply,map_smul,Finset.smul_sum]

private theorem right_inv (n : ℕ) (u : Ix n → ℂ) : jets n (poly n u) = u := by
  funext i
  change (∑ j, monomial (idx j) (u j)).coeff (idx i) = _
  simp [coeff_monomial,inj.eq_iff]

private theorem vanish (n : ℕ) (p : P) : jets n p = 0 ↔ p ∈ vars^n := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h d hd
    have hd' := hd
    rw [Finsupp.degree_eq_sum,Fintype.sum_bool] at hd'
    let i : Ix n := ⟨⟨Finsupp.degree d,hd⟩,⟨d true,by
      change d true < Finsupp.degree d + 1; rw [Finsupp.degree_eq_sum,Fintype.sum_bool]; omega⟩⟩
    have he : idx i = d := by
      ext b
      cases b <;> simp [idx,i,Finsupp.degree_eq_sum]
    rw [← he]
    exact congrFun h i
  · intro hp
    funext i
    exact hp (idx i) (by rw [deg]; exact i.1.isLt)

private theorem cut (p : P) (u v n : ℕ) (huv : u+v=n) {F : P} (hf : F ∈ vars^v) :
    jets n (poly u (jets u p) * F) = jets n (p * F) := by
  rw [← sub_eq_zero,← map_sub,← sub_mul,vanish,←huv,pow_add]
  apply Ideal.mul_mem_mul _ hf
  rw [← vanish,map_sub,right_inv,sub_self]

theorem dimension {R : Type} [CommRing R] [Algebra ℂ R] [Module.Finite ℂ R]
    (e : P →ₐ[ℂ] R) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {F G : P} (hf : F ∈ vars^a) (hg : G ∈ vars^b)
    (ker : ∀ p : P, e p = 0 → p ∈ vars^(a+b-1) ⊔ Ideal.span {F,G}) :
    a*b ≤ finrank ℂ R := by
  let n := a+b-1
  let E := e.toLinearMap.comp (poly n)
  let L : ((Ix (b-1) → ℂ) × (Ix (a-1) → ℂ)) →ₗ[ℂ] (Ix n → ℂ) :=
    { toFun := fun w => jets n (poly (b-1) w.1*F + poly (a-1) w.2*G)
      map_add' := fun u v => by simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]; abel
      map_smul' := fun r u => by simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,map_smul,smul_mul_assoc,map_add,smul_add] }
  have inc : LinearMap.ker E ≤ LinearMap.range L := by
    intro w hw
    obtain ⟨p,hp,q,hq,hpq⟩ := Submodule.mem_sup.mp
      (ker (poly n w) (LinearMap.mem_ker.mp hw))
    obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hq
    refine ⟨(jets (b-1) u,jets (a-1) v),?_⟩
    change jets n (poly _ (jets _ u)*F + poly _ (jets _ v)*G) = w
    rw [map_add,cut u _ _ _ (by unfold n; omega) hf,cut v _ _ _ (by unfold n; omega) hg,
        ←map_add,← zero_add (jets n _),← (vanish n p).mpr hp,←map_add,hpq,right_inv]
  have h1 := E.finrank_range_add_finrank_ker
  have h2 := (Submodule.finrank_mono inc).trans L.finrank_range_le
  have h3 := Submodule.finrank_le (LinearMap.range E)
  rw [finrank_pi] at h1
  rw [finrank_prod,finrank_pi,finrank_pi] at h2
  have hc : Fintype.card (Ix n) = a*b + Fintype.card (Ix (b-1)) + Fintype.card (Ix (a-1)) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [Nat.add_mul,Nat.add_mul,count,count,count]
    unfold n
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    rw [Nat.succ_sub_one,Nat.succ_sub_one,Nat.add_succ,Nat.succ_sub_one]
    simp only [Nat.succ_eq_add_one]
    ring
  omega

end MSW.Coord
