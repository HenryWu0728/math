module

public import MSW.Point
public import CKW.Zeros

@[expose] public section
noncomputable section
namespace MSW
variable {a b c : ℕ} {F : Type*} [Field F] {x y : F}

theorem gcd_one (d : CKW.Degrees a b c) (ha : x^a = 1) (hb : x^b = 1)
    (hc : x^c = 1) : x = 1 := by
  have eq := pow_gcd_eq_one.mpr ⟨pow_gcd_eq_one.mpr ⟨ha,hb⟩,hc⟩
  rwa [d.gcd,pow_one] at eq

theorem equilateral {x y : ℂ} (t : Torsion x y) {j : ℕ} (e : S x y j = 0) :
    (x^3)^j = 1 := by
  obtain ⟨n,hn,hx,hy⟩ := t
  have h (z : ℂ) (hz : z^n = 1) : starRingEnd ℂ (z^j) * z^j = 1 := by
    rw [Complex.conj_mul',norm_pow,Complex.norm_eq_one_of_pow_eq_one hz hn.ne']
    simp
  have h1 := h x hx
  have h2 := h y hy
  unfold S at e
  rw [show y^j = -1-x^j by linear_combination e,map_sub,map_neg,map_one] at h2
  rw [pow_right_comm]
  linear_combination x^j*(x^j-1)*h2 - (x^j-1)*(x^j+1)*h1

theorem Torsion.cube {x y : ℂ} (d : CKW.Degrees a b c)
    (p : Point a b c x y) (t : Torsion x y) : x^3 = 1 :=
  gcd_one d (equilateral t p.za) (equilateral t p.zb) (equilateral t p.zc)

def NoExceptions (a b c : ℕ) : Prop :=
  ∀ {x y : AlgebraicClosure ℚ}, Exceptional a b c x y → False

open MvPolynomial
theorem cube_of_zero (d : CKW.Degrees a b c) (h : NoExceptions a b c)
    {x y : ℂ} (p : Point a b c x y) : x^3 = 1 := by
  let f : CKW.Poly ℚ := X 0 * X 1 * X 2 * (X 0 ^ 3 - X 2 ^ 3)
  have hf : f ∈ (CKW.equations ℚ a b c).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=AlgebraicClosure ℚ),mem_vanishingIdeal_iff]
    intro w hw
    obtain ⟨e1,e2,e3⟩ := (CKW.zero_set w).mp hw
    simp only [f,map_mul,map_sub,map_pow,aeval_X]
    by_cases hw0 : w 0 = 0
    · simp [hw0]
    by_cases hw1 : w 1 = 0
    · simp [hw1]
    by_cases hw2 : w 2 = 0
    · simp [hw2]
    have fix (n : ℕ) (e : w 0^n+w 1^n+w 2^n=0) : S (w 0/w 2) (w 1/w 2) n = 0 := by
      rw [S,div_pow,div_pow]
      field_simp
      linear_combination e
    have q : Point a b c (w 0/w 2) (w 1/w 2) :=
      ⟨div_ne_zero hw0 hw2,div_ne_zero hw1 hw2,fix _ e1,fix _ e2,fix _ e3⟩
    let g : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift (R:=ℚ)).toRingHom
    have t : Torsion (g (w 0/w 2)) (g (w 1/w 2)) := by
      by_contra hn
      apply h (x:=w 0/w 2) (y:=w 1/w 2)
      refine ⟨q,?_⟩
      rintro ⟨n,hn',h1,h2⟩
      exact hn ⟨n,hn',by rw [← map_pow,h1,map_one],by rw [← map_pow,h2,map_one]⟩
    have transport (u v : AlgebraicClosure ℚ) (n : ℕ) (z : S u v n = 0) :
        S (g u) (g v) n = 0 := by simpa [S] using congrArg g z
    have cube := t.cube d ⟨(map_ne_zero_iff g g.injective).mpr q.hx,
      (map_ne_zero_iff g g.injective).mpr q.hy,transport _ _ _ q.za,
      transport _ _ _ q.zb,transport _ _ _ q.zc⟩
    rw [← map_pow,← map_one g] at cube
    have hc := g.injective cube
    rw [div_pow,div_eq_iff (pow_ne_zero _ hw2),one_mul] at hc
    rw [hc,sub_self,mul_zero]
  obtain ⟨n,hn⟩ := hf
  let w : Fin 3 → ℂ := ![x,y,1]
  have fix (j : ℕ) (e : S x y j = 0) : w 0^j+w 1^j+w 2^j = 0 := by
    change x^j+y^j+1^j=0
    rw [one_pow]
    unfold S at e
    linear_combination e
  have hw := (CKW.zero_set (a:=a) (b:=b) (c:=c) w).mpr ⟨fix _ p.za,fix _ p.zb,fix _ p.zc⟩
  have he := mem_zeroLocus_iff.mp hw _ hn
  rw [map_pow] at he
  have he' := eq_zero_of_pow_eq_zero he
  simpa [f,w,p.hx,p.hy,sub_eq_zero] using he'
end MSW
