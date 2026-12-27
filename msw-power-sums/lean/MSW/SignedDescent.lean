module

public import MSW.SignedAtTwo
public import MSW.SignedGlobal

@[expose] public section
noncomputable section
namespace MSW
namespace Signed

variable {a b c : ℕ} {x y : A} {I J K D : ℚ}

private theorem descend (ha : 0 < a) (hb : 0 < b) (h : SignedLocalUniqueness a b c)
    (p : SignedExceptional a b c x y) :
    ∃ I J K D : ℚ, Invariants (c-b) I J K D x y := by
  let f : A →ₐ[ℚ] PadicAlgCl 2 := IsAlgClosed.lift
  have fixed (g : A ≃ₐ[ℚ] A) :
      values (c-b) x y = values (c-b) (g x) (g y) := by
    have e := at_two ha hb h (p.map f.toRingHom) ((p.map g.toRingEquiv.toRingHom).map f.toRingHom)
    simp only [values,Prod.mk.injEq] at e ⊢
    change _ ∧ _ ∧ _ ∧ _ at e
    refine ⟨f.injective ?_,f.injective ?_,f.injective ?_,f.injective ?_⟩ <;>
      simp only [map_add,map_mul,map_div₀,map_pow,map_one,map_sub]
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    · exact e.2.2.2
  have rat (z : A) (hz : ∀ g : A ≃ₐ[ℚ] A, g z = z) : ∃ r : ℚ, (r : A) = z := by
    obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) z).mpr hz
    exact ⟨r,by simpa using hr⟩
  let v := values (c-b) x y
  have r1 := rat v.1 (fun g ↦ by
    simp only [v,values,map_add,map_mul,map_div₀,map_pow,map_one]
    exact congrArg Prod.fst (fixed g).symm)
  have r2 := rat v.2.1 (fun g ↦ by
    simp only [v,values,map_add,map_mul,map_div₀,map_one]
    exact congrArg (fun w ↦ w.2.1) (fixed g).symm)
  have r3 := rat v.2.2.1 (fun g ↦ by
    simp only [v,values,map_add,map_mul,map_div₀,map_pow]
    exact congrArg (fun w ↦ w.2.2.1) (fixed g).symm)
  have r4 := rat v.2.2.2 (fun g ↦ by
    simp only [v,values,map_sub,map_mul,map_div₀,map_pow,map_one]
    exact congrArg (fun w ↦ w.2.2.2) (fixed g).symm)
  obtain ⟨I,hi⟩ := r1
  obtain ⟨J,hj⟩ := r2
  obtain ⟨K,hk⟩ := r3
  obtain ⟨D,hd⟩ := r4
  exact ⟨I,J,K,D,hi,hj,hk,hd⟩

open MSW.Finite

section
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p}

private lemma unitSum {m : ℕ} (ho : Odd m)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖x^m+y^m‖ = 1) : ‖x+y‖ = 1 := by
  refine le_antisymm (addLe hx.le hy.le) ?_
  have h := powerDiff hx.le (show ‖-y‖ ≤ 1 by rw [norm_neg, hy]) m
  rwa [ho.neg_pow, sub_neg_eq_add, sub_neg_eq_add, hz] at h

private lemma joint_unit {m : ℕ} (ho : Odd m) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (sm : S x y m = 0) (joint : (J : PadicAlgCl p) = (x+y+1)*(x*y+x+y)/(x*y)) :
    ‖((J-1:ℚ) : PadicAlgCl p)‖ = 1 := by
  have hxy : ‖x*y‖ = 1 := by rw [norm_mul, hx, hy, one_mul]
  unfold S at sm
  have hxy' := unitSum ho hx hy (by
    rw [show x^m+y^m = -1 by linear_combination sm, norm_neg, norm_one])
  have hx' := unitSum ho hx (norm_one (α := PadicAlgCl p)) (by
    rw [one_pow, show x^m+1 = -y^m by linear_combination sm, norm_neg, norm_pow, hy, one_pow])
  have hy' := unitSum ho hy (norm_one (α := PadicAlgCl p)) (by
    rw [one_pow, show y^m+1 = -x^m by linear_combination sm, norm_neg, norm_pow, hx, one_pow])
  have hne := norm_ne_zero_iff.mp (hxy.trans_ne one_ne_zero)
  rw [Rat.cast_sub, Rat.cast_one, joint, div_sub_one hne,
    show (x+y+1)*(x*y+x+y)-x*y = (x+y)*(x+1)*(y+1) by ring, norm_div, norm_mul,
    norm_mul, hx', hy', hxy', hxy]
  norm_num

end

private theorem at_prime (ha : 0 < a) (hb : 0 < b) (cop : (a.gcd b).gcd c = 1)
    (e : SignedExceptional a b c x y) (iv : Invariants (c-b) I J K D x y)
    (p : ℕ) [Fact p.Prime] : ‖(I : PadicAlgCl p)‖ ≤ 1 ∧ ‖((J-1:ℚ) : PadicAlgCl p)‖ = 1 ∧
      ‖(K : PadicAlgCl p)‖ ≤ 1 := by
  let f : A →+* PadicAlgCl p := (IsAlgClosed.lift (R:=ℚ)).toRingHom
  have r := e.map f
  obtain ⟨hx,hy⟩ := r.units ha hb
  have hxy : ‖f x*f y‖ = 1 := by rw [norm_mul, hx, hy, one_mul]
  have h1 := addLe (addLe hx.le hy.le) (norm_one (α := PadicAlgCl p)).le
  have h2 := addLe (addLe hxy.le hx.le) hy.le
  have h : Invariants (c-b) I J K D (f x) (f y) := by
    constructor
    · simpa using congrArg f iv.first
    · simpa using congrArg f iv.joint
    · simpa using congrArg f iv.second
    · simpa using congrArg f iv.diff
  refine ⟨?_,?_,?_⟩
  · rw [h.first,norm_div,hxy,div_one]
    exact powerLe h1 _
  · rcases Nat.even_or_odd a with ea|oa
    · rcases Nat.even_or_odd b with eb|ob
      · have oc : Odd c := by
          apply Nat.not_even_iff_odd.mp
          intro ec
          have hd := Nat.dvd_gcd (Nat.dvd_gcd (even_iff_two_dvd.mp ea)
            (even_iff_two_dvd.mp eb)) (even_iff_two_dvd.mp ec)
          rw [cop] at hd
          omega
        exact joint_unit oc hx hy r.zc h.joint
      exact joint_unit ob hx hy r.zb h.joint
    · refine joint_unit oa (by rw [norm_inv,hx,inv_one]) (by rw [norm_inv,hy,inv_one]) r.za ?_
      have ux := r.hx
      have uy := r.hy
      rw [h.joint]
      field_simp
      ring
  · rw [h.second,norm_div,norm_pow (f x*f y),hxy,one_pow,div_one]
    exact powerLe h2 _

private theorem no_algebraic (ha : 0 < a) (hb : 0 < b) (bc : b<c)
    (cop : (a.gcd b).gcd c = 1) (h : SignedLocalUniqueness a b c)
    (e : SignedExceptional a b c x y) : False := by
  obtain ⟨I,J,K,D,iv⟩ := descend ha hb h e
  have H := at_prime ha hb cop e iv
  have intK := integral (q:=K) (fun p _ => (H p).2.2)
  apply signed_global_exclusion ha hb bc cop e.hx e.hy e.nt e.za e.zb e.zc iv _ intK
  constructor
  · exact integral (fun p _ => (H p).1)
  · rcases rationalUnit (q:=J-1) (fun p _ => (H p).2.1) with h'|h'
    · right; linarith
    · left; linarith
  · obtain ⟨k,hk⟩ := intK
    exact ⟨3*k,by rw [hk]; push_cast; rfl⟩
  · exact Or.inl intK

open MvPolynomial

/-- Clear the two negative powers before applying the Nullstellensatz. -/
private def equations (a b c : ℕ) : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {(X 0 * X 1)^a + X 0^a + X 1^a,
    1 + X 0^b + X 1^b, 1 + X 0^c + X 1^c}

private theorem zeros {F : Type*} [Field F] [Algebra ℚ F] (w : Fin 2 → F)
    (hx : w 0 ≠ 0) (hy : w 1 ≠ 0) :
    w ∈ zeroLocus F (equations a b c) ↔
    S (w 0)⁻¹ (w 1)⁻¹ a = 0 ∧ S (w 0) (w 1) b = 0 ∧ S (w 0) (w 1) c = 0 := by
  have clear : (w 0 * w 1)^a + w 0^a + w 1^a = 0 ↔ S (w 0)⁻¹ (w 1)⁻¹ a = 0 := by
    rw [S,mul_pow,inv_pow,inv_pow]
    field_simp
    constructor <;> intro h <;> linear_combination h
  simp [equations,zeroLocus_span,clear,S]

private theorem common_period (ha : 0<a) (hb : 0<b) (bc : b<c)
    (cop : (a.gcd b).gcd c = 1) (h : SignedLocalUniqueness a b c)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (za : S x⁻¹ y⁻¹ a = 0)
    (zb : S x y b = 0) (zc : S x y c = 0) : (x^3)^b = 1 := by
  let f : MvPolynomial (Fin 2) ℚ := X 0 * X 1 * ((X 0 ^ 3)^b - 1)
  have hf : f ∈ (equations a b c).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=A),mem_vanishingIdeal_iff]
    intro w hw
    simp only [f,map_mul,map_sub,map_pow,aeval_X,map_one]
    by_cases h0 : w 0 = 0
    · simp [h0]
    by_cases h1 : w 1 = 0
    · simp [h1]
    obtain ⟨e1,e2,e3⟩ := (zeros w h0 h1).mp hw
    have tor : Torsion (w 0) (w 1) := by
      by_contra nt
      exact no_algebraic ha hb bc cop h ⟨h0,h1,e1,e2,e3,nt⟩
    let g : A →+* ℂ := (IsAlgClosed.lift (R:=ℚ)).toRingHom
    have tg : Torsion (g (w 0)) (g (w 1)) := by
      obtain ⟨n,hn,hx',hy'⟩ := tor
      exact ⟨n,hn,by rw [← map_pow,hx',map_one],by rw [← map_pow,hy',map_one]⟩
    have e : (w 0^3)^b = 1 := by
      apply g.injective
      rw [map_pow,map_pow,map_one]
      exact equilateral tg (by simpa [S] using congrArg g e2)
    rw [e,sub_self,mul_zero]
  obtain ⟨n,hn⟩ := hf
  let w : Fin 2 → ℂ := ![x,y]
  have hw : w ∈ zeroLocus ℂ (equations a b c) := (zeros w hx hy).mpr ⟨za,zb,zc⟩
  have he := mem_zeroLocus_iff.mp hw _ hn
  rw [map_pow] at he
  have he' := eq_zero_of_pow_eq_zero he
  simpa [f,w,hx,hy,sub_eq_zero] using he'

end Signed

/-- The signed local uniqueness statement suffices to rule out every
nontorsion complex zero with one negative and two positive indices. -/
theorem descent_signed {a b c : ℕ} (ha : 0<a) (hb : 0<b) (bc : b<c)
    (cop : (a.gcd b).gcd c=1) (localUniq : SignedLocalUniqueness a b c)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (nt : ¬ Torsion x y)
    (za : S x⁻¹ y⁻¹ a=0) (zb : S x y b=0) (zc : S x y c=0) : False := by
  apply nt
  refine ⟨3*b,by positivity,?_,?_⟩
  · rw [pow_mul]
    exact Signed.common_period ha hb bc cop localUniq hx hy za zb zc
  · rw [pow_mul]
    exact Signed.common_period ha hb bc cop localUniq hy hx
      (by simpa [S,add_right_comm] using za)
      (by simpa [S,add_right_comm] using zb)
      (by simpa [S,add_right_comm] using zc)

end MSW
