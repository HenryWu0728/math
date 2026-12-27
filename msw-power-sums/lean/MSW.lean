module

public import MSW.ZMixed
public import MSW.SignedDescent
public import MSW.SignedSharp
public import MSW.SectionSeven

@[expose] public section

/-!
# Common zeros of three power sums

Melánová–Sturmfels–Winter, Conjecture 12. The projective classification is
stated for nonzero homogeneous representatives. A single choice of ω with
ω³ = 1 and ω ≠ 1 specifies the two possible full-support classes. Theorem 1.2 counts zeros over all
integer indices. Its sharpness witness is the root triple of T³ + T − 1.
Theorems 7.1 and 7.2 give the generic degree and the exact stabilization
indices before and after saturation by the coordinate product.
-/

noncomputable section
namespace MSW
variable {a b c : ℕ}

theorem mixed_uniqueness (d : CKW.Degrees a b c) (ev : 2 ∣ a*b*c) :
    LocalUniqueness a b c := by
  intro R k _ _ _ D _ _ _ F _ f hf x y X Y hx hy hX hY p q
  have cyc {u v : R} (hu : D.rd u≠0) (hv : D.rd v≠0) (r : Exceptional a b c (f u) (f v)) :
      D.rd u^3=1 ∧ D.rd v^3=1 := by
    apply D.mixed_residue d ev hu hv (Place.odd_unmap f hf r.za)
      (Place.odd_unmap f hf r.zb) (Place.odd_unmap f hf r.zc)
    rintro ⟨n,hn,a',b'⟩
    exact r.nt ⟨n,hn,by rw [←map_pow,a',map_one],by rw [←map_pow,b',map_one]⟩
  obtain ⟨cx,cy⟩ := cyc hx hy p
  obtain ⟨cX,cY⟩ := cyc hX hY q
  exact D.cyclo_values d ev f hf x y X Y cx cy cX cY p q

theorem noExceptions (d : CKW.Degrees a b c) : NoExceptions a b c := by
  by_cases ev : 2 ∣ a*b*c
  · exact of_uniqueness d (at_two (mixed_uniqueness d ev) (units_at_two d))
  rw [Nat.prime_two.dvd_mul,Nat.prime_two.dvd_mul] at ev
  push Not at ev
  exact odd_noExceptions d (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp ev.1.1))
    (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp ev.1.2))
    (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp ev.2))

/-- Theorem 1.1, with the two primitive cube roots quantified together. -/
theorem classification (ap : 0<a) (ab : a<b) (bc : b<c)
    (cop : (a.gcd b).gcd c=1) (x y z : ℂ) (nz : x≠0 ∨ y≠0 ∨ z≠0) :
    (x^a+y^a+z^a=0 ∧ x^b+y^b+z^b=0 ∧ x^c+y^c+z^c=0) ↔
      (¬ 2 ∣ a*b*c ∧ ((x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0))) ∨
      (¬ 3 ∣ a*b*c ∧ ∃ w : ℂ, w^3=1 ∧ w≠1 ∧ x=z*w ∧ y=z*w^2) :=
  iff_listed ⟨ap,ab,bc,cop⟩ (noExceptions ⟨ap,ab,bc,cop⟩) nz

private theorem cube_roots {ω w : ℂ} (h : ω^3=1) (n : ω≠1) (g : w^3=1) (m : w≠1) :
    w=ω ∨ w=ω^2 := by
  by_cases e : w=ω
  · exact .inl e
  have aux (v : ℂ) (hv : v^3=1) (nv : v≠1) : v^2+v+1=0 :=
    (mul_eq_zero.mp (show (v-1)*(v^2+v+1)=0 by linear_combination hv)).resolve_left
      (sub_ne_zero.mpr nv)
  have u := (mul_eq_zero.mp (show (w-ω)*(w+ω+1)=0 by
    linear_combination aux w g m - aux ω h n)).resolve_left (sub_ne_zero.mpr e)
  exact .inr (by linear_combination u - aux ω h n)

/-- Melánová–Sturmfels–Winter Conjecture 12, with both possible rows
and all five projective classes explicit. The two rows can coexist. -/
theorem conjecture12 (ap : 0<a) (ab : a<b) (bc : b<c)
    (cop : (a.gcd b).gcd c=1) (ω : ℂ) (hω : ω^3=1) (nω : ω≠1)
    (x y z : ℂ) (nz : x≠0 ∨ y≠0 ∨ z≠0) :
    (x^a+y^a+z^a=0 ∧ x^b+y^b+z^b=0 ∧ x^c+y^c+z^c=0) ↔
      (¬ 2 ∣ a*b*c ∧ ((x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0))) ∨
      (¬ 3 ∣ a*b*c ∧ ((x=z*ω ∧ y=z*ω^2) ∨ (x=z*ω^2 ∧ y=z*ω))) := by
  rw [classification ap ab bc cop x y z nz]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  have h4 : (ω^2)^2=ω := by linear_combination ω*hω
  constructor
  · rintro ⟨w,g,m,hx,hy⟩
    rcases cube_roots hω nω g m with rfl|rfl
    · exact .inl ⟨hx,hy⟩
    · exact .inr ⟨hx,by rwa [h4] at hy⟩
  · rintro (⟨hx,hy⟩|⟨hx,hy⟩)
    · exact ⟨ω,hω,nω,hx,hy⟩
    · have ne : ω^2≠1 := by intro e; rw [e,one_pow] at h4; exact nω h4.symm
      exact ⟨ω^2,by rw [pow_right_comm,hω,one_pow],ne,hx,by rwa [h4]⟩

/-- Local uniqueness in the mixed-sign case. Each branch compares the four
invariants of two hypothetical exceptional points over the same place. -/
theorem signed_uniqueness (ha : 0<a) (hb : 0<b) (bc : b<c) (cop : (a.gcd b).gcd c=1) :
    SignedLocalUniqueness a b c := by
  intro R k _ _ _ D _ _ _ F _ f hf x y X Y hx hy hX hY p q
  by_cases ev : 2 ∣ a*b*c
  · have alt : ¬(Odd (-(a:ℤ)) ∧ Odd (b:ℤ) ∧ Odd (c:ℤ)) := by
      rw [Nat.prime_two.dvd_mul,Nat.prime_two.dvd_mul] at ev
      simp only [Int.odd_iff]
      omega
    have cyc {u v : R} (hu : D.rd u ≠ 0) (hv : D.rd v ≠ 0)
        (r : SignedExceptional a b c (f u) (f v)) : D.rd u^3=1 ∧ D.rd v^3=1 := by
      have za := D.zodd_unmap_neg f hf hu hv r.za
      have zb : ZS u v (b:ℤ)=0 := by simpa only [S,ZS,zp_nat] using Place.odd_unmap f hf r.zb
      have zc : ZS u v (c:ℤ)=0 := by simpa only [S,ZS,zp_nat] using Place.odd_unmap f hf r.zc
      apply D.zmixed_residue (a:=-(a:ℤ)) (b:=(b:ℤ)) (c:=(c:ℤ))
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simpa using cop) alt hu hv za zb zc
      rintro ⟨n,hn,ex,ey⟩
      exact r.nt ⟨n,hn,by rw [←map_pow,ex,map_one],by rw [←map_pow,ey,map_one]⟩
    obtain ⟨cx,cy⟩ := cyc hx hy p
    obtain ⟨cX,cY⟩ := cyc hX hY q
    exact D.zcyclo_values ha hb bc cop ev f hf x y X Y cx cy cX cY p q
  rw [Nat.prime_two.dvd_mul,Nat.prime_two.dvd_mul] at ev
  exact D.zodd_values ha hb bc cop (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
    (Nat.odd_iff.mpr (by omega)) f hf x y X Y hx hy hX hY p q

theorem no_signed_exceptions (ha : 0<a) (hb : 0<b) (bc : b<c) (cop : (a.gcd b).gcd c=1)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (nt : ¬ Torsion x y)
    (za : S x⁻¹ y⁻¹ a=0) (zb : S x y b=0) (zc : S x y c=0) : False :=
  descent_signed ha hb bc cop (signed_uniqueness ha hb bc cop) hx hy nt za zb zc

/-- Theorem 1.2. With a nontorsion ratio, at most two integer indices
give a vanishing power sum. The extended cardinal also rules out an
infinite set of zero indices. -/
theorem theorem_1_2 {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (nt : (¬ ∃ n : ℕ, 0<n ∧ (x/y)^n=1) ∨
      (¬ ∃ n : ℕ, 0<n ∧ (y/z)^n=1) ∨ (¬ ∃ n : ℕ, 0<n ∧ (x/z)^n=1)) :
    {n : ℤ | x^n + y^n + z^n = 0}.encard ≤ 2 :=
  signed_bound noExceptions no_signed_exceptions hx hy hz nt

/-- Sharpness in Theorem 1.2. The three distinct roots of T³ + T − 1
satisfy the hypotheses and have exactly the two zero indices 1 and 11. -/
theorem sharpness :
    ∃ x y z : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x^3+x-1=0 ∧ y^3+y-1=0 ∧ z^3+z-1=0 ∧
      ((¬ ∃ n : ℕ, 0<n ∧ (x/y)^n=1) ∨
      (¬ ∃ n : ℕ, 0<n ∧ (y/z)^n=1) ∨ (¬ ∃ n : ℕ, 0<n ∧ (x/z)^n=1)) ∧
      {n : ℤ | x^n+y^n+z^n=0} = {1,11} ∧ {n : ℤ | x^n+y^n+z^n=0}.encard = 2 := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz,fx,fy,fz,nt,e⟩ := signed_sharp noExceptions no_signed_exceptions
  exact ⟨x,y,z,hx,hy,hz,xy,xz,yz,fx,fy,fz,nt,e,by rw [e,Set.encard_pair (by decide : (1:ℤ) ≠ 11)]⟩

/-- The same nonempty principal open set gives the count of ordered
affine inverse images and both complete ideal quotient chains. -/
theorem recovery (ha : 0<a) (hab : a<b) (hbc : b<c) (hg : (a.gcd b).gcd c=1) :
    Generically fun A B C =>
      (fiber a b c A B C).Finite ∧
      a*b*c = (fiber a b c A B C).ncard + coordinateLoss a b c + 2 * mu a b c ∧
      (∀ k, stable (torusIdeal a b c A B C) k ↔ cubeIndex a b c ≤ k) ∧
      (∀ k, stable (homogeneousIdeal a b c A B C) k ↔ globalIndex a b c ≤ k) := by
  obtain ⟨ω,hw,hn⟩ := Recovery.primitive_cube
  exact section_seven (ω:=ω) ⟨ha,hab,hbc,hw,hn,conjecture12 ha hab hbc hg ω hw hn⟩

/-- Theorem 7.1. The generic degree counts ordered complex triples.
The extended cardinality also asserts finiteness of the fiber. -/
theorem theorem_7_1 (ha : 0<a) (hab : a<b) (hbc : b<c) (hg : (a.gcd b).gcd c=1) :
    Generically fun A B C =>
      (fiber a b c A B C).encard = ↑(a*b*c - coordinateLoss a b c - 2 * mu a b c) := by
  refine (recovery ha hab hbc hg).mono ?_
  rintro A B C ⟨hf,h,_,_⟩
  rw [← hf.cast_ncard_eq,ENat.natCast_inj]
  omega

/-- Theorem 7.2. Exact first stabilization of the ideal quotient by t
after saturation by XYZ and for the original homogeneous ideal. -/
theorem theorem_7_2 (ha : 0<a) (hab : a<b) (hbc : b<c) (hg : (a.gcd b).gcd c=1) :
    Generically fun A B C =>
      IsLeast {k : ℕ | stable (torusIdeal a b c A B C) k} (cubeIndex a b c) ∧
      IsLeast {k : ℕ | stable (homogeneousIdeal a b c A B C) k} (globalIndex a b c) := by
  refine (recovery ha hab hbc hg).mono ?_
  rintro A B C ⟨_,_,hs,hi⟩
  exact ⟨least_stable hs,least_stable hi⟩

end MSW
