module

public import MSW.Mixed

@[expose] public section

/-! The positive-index classification, independent of the signed and generic cases. -/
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

end MSW
