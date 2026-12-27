module

public import MSW.Factors

@[expose] public section
noncomputable section
namespace MSW.Recovery

/-- The rank of an Artinian algebra is the sum of the lengths of its
local factors over the algebraically closed ground field. -/
theorem product_rank {R : Type} [CommRing R] [Algebra ℂ R] {ι : Type} [Fintype ι]
    {L : ι → Type} [∀ i, CommRing (L i)] [∀ i, Algebra ℂ (L i)]
    [∀ i, FiniteDimensional ℂ (L i)]
    (q : ∀ i, R →ₐ[ℂ] L i) (bij : Function.Bijective (fun r i => q i r)) :
    Module.finrank ℂ R = ∑ i, Module.finrank ℂ (L i) :=
  (LinearEquiv.ofBijective (AlgHom.pi q).toLinearMap bij).finrank_eq.trans
    (Module.finrank_pi_fintype ℂ)

/-- Stabilization after saturation by `u` is equivalent to the vanishing of
`t^k` in every factor supported at a zero of `t` where `u` is invertible.
The forward implication tests multiples of individual factor idempotents.
In the reverse implication there is a common saturation exponent because
the family of factors is finite. -/
theorem product_index {R : Type} [CommRing R] [Algebra ℂ R] {ι : Type} [Finite ι]
    {L : ι → Type} [∀ i, CommRing (L i)] [∀ i, Algebra ℂ (L i)]
    (q : ∀ i, R →ₐ[ℂ] L i) (f : ∀ i, L i →ₐ[ℂ] ℂ)
    (fac : ∀ i, Factor (q i) (f i)) (bij : Function.Bijective (fun r i => q i r))
    (t u : R) (k : ℕ) :
    (∀ r : R, (∃ n : ℕ, r*t^(k+1)*u^n=0) → ∃ n : ℕ, r*t^k*u^n=0) ↔
      ∀ i, f i (q i t) = 0 → f i (q i u) ≠ 0 → (q i t)^k=0 := by
  classical
  constructor
  · intro stable i ht hu
    obtain ⟨e,he⟩ := bij.surjective (Pi.single i 1)
    have hq (j : ι) : q j e = Pi.single (M:=L) i 1 j := congrFun he j
    have step (m : ℕ) (h : (q i t)^(k+m)=0) : (q i t)^k=0 := by
      induction m with
      | zero => exact h
      | succ m ih =>
        apply ih
        have vanish : e*t^m*t^(k+1)*u^0=0 := by
          apply bij.injective
          funext j
          change q j (e*t^m*t^(k+1)*u^0) = q j 0
          by_cases hji : j=i
          · subst j
            rw [map_mul,map_mul,map_mul,hq,Pi.single_eq_same,one_mul,map_pow,map_pow,
              ←pow_add,show m+(k+1) = k+m.succ by omega,h,zero_mul,map_zero]
          · rw [map_mul,map_mul,map_mul,hq,Pi.single_eq_of_ne hji,zero_mul,zero_mul,zero_mul,
              map_zero]
        obtain ⟨n,hn⟩ := stable (e*t^m) ⟨0,vanish⟩
        have hv := congrArg (q i) hn
        rw [map_mul,map_mul,map_mul,hq,Pi.single_eq_same,one_mul,map_pow,map_pow,←pow_add,
          Nat.add_comm m k,map_pow,map_zero] at hv
        apply (((fac i).unit _ hu).pow n).mul_left_inj.mp
        rw [hv,zero_mul]
    obtain ⟨N,hN⟩ := (fac i).nil _ ht
    exact step N (by rw [pow_add,hN,mul_zero])
  · intro localVanishing r hr
    obtain ⟨n,hn⟩ := hr
    have aux (i : ι) : ∃ m : ℕ, q i r * (q i t)^k * (q i u)^m = 0 := by
      by_cases ht : f i (q i t)=0
      · by_cases hu : f i (q i u)=0
        · obtain ⟨m,hm⟩ := (fac i).nil _ hu
          exact ⟨m,by rw [hm,mul_zero]⟩
        · exact ⟨0,by rw [localVanishing i ht hu,mul_zero,zero_mul]⟩
      · have h := congrArg (q i) hn
        rw [map_mul,map_mul,map_pow,map_pow,map_zero,pow_succ,←mul_assoc,mul_right_comm] at h
        refine ⟨n,((fac i).unit _ ht).mul_left_inj.mp ?_⟩
        rw [h,zero_mul]
    choose m hm using aux
    obtain ⟨M,hM⟩ := (Set.finite_range m).bddAbove
    refine ⟨M,bij.injective ?_⟩
    funext i
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (hM (Set.mem_range_self i))
    rw [map_mul,map_mul,map_pow,map_pow,hd,pow_add,←mul_assoc,hm,zero_mul,map_zero]

end MSW.Recovery
