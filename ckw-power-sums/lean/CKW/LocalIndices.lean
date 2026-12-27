module

public import CKW.Indices

@[expose] public section
noncomputable section
namespace CKW.Place

/-- At a common unit zero the three degrees have the same 3-adic order.
Remove a common factor of three by cubing both coordinates. As soon as
one degree is prime to three, the exact local obstruction rules out a
multiple of three among the other two. -/
theorem equal_indices {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    [CharP k 3] [PerfectRing k 3] (D : Place R k) {x y : R} {a b c : ℕ}
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (za : S x y a = 0) (zb : S x y b = 0) (zc : S x y c = 0) :
    vIndex a = vIndex b ∧ vIndex b = vIndex c := by
  induction a using Nat.strong_induction_on generalizing b c x y with
  | ind a ih =>
    by_cases ha : 3 ∣ a
    · by_cases hb : 3 ∣ b
      · by_cases hc : 3 ∣ c
        · obtain ⟨a,rfl⟩ := ha
          obtain ⟨b,rfl⟩ := hb
          obtain ⟨c,rfl⟩ := hc
          simp only [S,pow_mul] at za zb zc
          obtain ⟨u,v⟩ := ih a (by omega) (b:=b) (c:=c) (x:=x^3) (y:=y^3)
            (by rw [map_pow];exact pow_ne_zero _ hx) (by rw [map_pow];exact pow_ne_zero _ hy)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) za zb zc
          have step (i : ℕ) (hi : 0 < i) : vIndex (3*i) = vIndex i + 1 := by
            simpa [mul_comm] using vIndex_mul hi 1
          rw [step a (by omega),step b (by omega),step c (by omega),u,v]
          exact ⟨rfl,rfl⟩
        exact ((Base.mk hx hy hc zc).close ap bp ha bc ab.symm za zb).elim
      exact ((Base.mk hx hy hb zb).close ap cp ha bc.symm ac.symm za zc).elim
    have B := Base.mk (D:=D) hx hy ha za
    by_cases hb : 3 ∣ b
    · exact (B.close bp cp hb ac.symm bc.symm zb zc).elim
    by_cases hc : 3 ∣ c
    · exact (B.close cp bp hc ab.symm bc zc zb).elim
    simp [vIndex,multiplicity_eq_zero_of_not_dvd ha,multiplicity_eq_zero_of_not_dvd hb,
      multiplicity_eq_zero_of_not_dvd hc]

end CKW.Place
