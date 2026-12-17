module

public import CKW.Sufficient

@[expose] public section

noncomputable section
namespace CKW
variable {a b c : ℕ}

open MvPolynomial

theorem regular_no_line (reg : RingTheory.Sequence.IsRegular P
    [powerSum ℂ a,powerSum ℂ b,powerSum ℂ c]) (x y : ℂ)
    (ha : 1+x^a+y^a=0) (hb : 1+x^b+y^b=0) (hc : 1+x^c+y^c=0) : False := by
  let u : P := X 1-C x*X 0
  let v : P := X 2-C y*X 0
  have h (j : ℕ) (hz : 1+x^j+y^j=0) : powerSum ℂ j ∈ Ideal.span {u,v} := by
    obtain ⟨p,hp⟩ := sub_dvd_pow_sub_pow (X 1 : P) (C x*X 0) j
    obtain ⟨q,hq⟩ := sub_dvd_pow_sub_pow (X 2 : P) (C y*X 0) j
    have e := congrArg (C (σ:=Fin 3)) hz
    rw [map_add,map_add,map_one,map_pow,map_pow,map_zero] at e
    rw [mul_pow] at hp hq
    refine Ideal.mem_span_pair.mpr ⟨p,q,?_⟩
    unfold u v powerSum
    linear_combination -hp-hq-X 0^j*e
  exact two_generators reg (zero_proper (by simp [u,v])) (h a ha) (h b hb) (h c hc)

theorem witnesses (h : Degrees a b c) (hd : ¬6 ∣ a*b*c) :
    ∃ x y : ℂ, 1+x^a+y^a=0 ∧ 1+x^b+y^b=0 ∧ 1+x^c+y^c=0 := by
  by_cases he : 2 ∣ a*b*c
  · have ht : ¬3 ∣ a*b*c := fun e ↦ hd
      ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd he e)
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0<2)
    let w := (r-1)/2
    have hw : 1+w+w^2=0 := by unfold w;linear_combination hr/4
    have h3 : w^3=1 := by linear_combination (w-1)*hw
    have H (j : ℕ) (hj : ¬3 ∣ j) : 1+w^j+(w^2)^j=0 := by
      rw [pow_right_comm]
      rcases (show j=3*(j/3)+1 ∨ j=3*(j/3)+2 by omega) with e|e
      · conv_lhs => rw [e,pow_add,pow_mul,h3,one_pow,one_mul,pow_one]
        exact hw
      · conv_lhs => rw [e,pow_add,pow_mul,h3,one_pow,one_mul]
        rw [← pow_mul,show 2*2=3+1 by decide,pow_succ w 3,h3,one_mul]
        linear_combination hw
    rw [Nat.prime_three.dvd_mul,Nat.prime_three.dvd_mul] at ht
    exact ⟨w,w^2,H _ (by tauto),H _ (by tauto),H _ (by tauto)⟩
  · have H (j : ℕ) (hj : ¬2 ∣ j) (hp : 0<j) : 1+(-1:ℂ)^j+0^j=0 := by
      have ho : Odd j := ⟨j/2,by omega⟩
      rw [ho.neg_one_pow,zero_pow hp.ne'];ring
    rw [Nat.prime_two.dvd_mul,Nat.prime_two.dvd_mul] at he
    exact ⟨-1,0,H _ (by tauto) h.ap,H _ (by tauto) (h.ap.trans h.ab),
      H _ (by tauto) ((h.ap.trans h.ab).trans h.bc)⟩

theorem necessary (h : Degrees a b c)
    (reg : RingTheory.Sequence.IsRegular P [powerSum ℂ a,powerSum ℂ b,powerSum ℂ c]) :
    6 ∣ a*b*c := by
  by_contra e
  obtain ⟨x,y,ha,hb,hc⟩ := witnesses h e
  exact regular_no_line reg x y ha hb hc
