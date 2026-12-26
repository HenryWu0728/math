module

public import MSW.Mixed

@[expose] public section

/-!
# Common zeros of three power sums

Melánová–Sturmfels–Winter, Conjecture 12. The projective classification is
stated for nonzero homogeneous representatives. A single choice of ω with
ω³ = 1 and ω ≠ 1 specifies the two possible full-support classes.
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

end MSW
