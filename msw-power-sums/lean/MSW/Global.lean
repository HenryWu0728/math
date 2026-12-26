module

public import MSW.Trace
public import MSW.FiniteK
public import MSW.Finite
public import MSW.Two
public import MSW.Odd
public import MSW.Classification

@[expose] public section
noncomputable section
namespace MSW
variable {F : Type*} [Field F] [CharZero F] {x y : F} {a b c : ℕ} {I J K D : ℚ}

theorem first_exclusion (d : CKW.Degrees a b c) (p : Exceptional a b c x y)
    (inv : Invariants (b-a) I J K D x y) (hi : IntegralInvariants a b c I J K)
    (s : x+y+1=0) : False := by
  have hx := p.hx
  have hy := p.hy
  have eq := inv.second
  rcases bound_K d p inv hi s with hk|⟨k,dv,hk⟩
  · apply Rec.third.exclude d p.toPoint
    rw [hk] at eq
    push_cast at eq
    refine ⟨3*(x*y+x+y)/(x*y),by simp [s],?_,?_⟩
    · norm_num
      field_simp at eq ⊢
      linear_combination eq
    · norm_num
      field_simp at eq ⊢
      linear_combination 9*eq
  · apply (Rec.first dv).exclude d p.toPoint
    rw [hk] at eq
    push_cast at eq
    refine ⟨(x*y+x+y)/(x*y),by simp [s],?_,?_⟩ <;>
      push_cast <;> rw [eq] <;> field_simp

theorem main_scale (p : Point a b c x y) (inv : Invariants (b-a) I J K D x y)
    {i j : ℤ} (ii : I = i) (jj : J = j) :
    Rec.Represents ⟨i,-i*j,i^2⟩ x y := by
  have hx := p.hx
  have hy := p.hy
  have ei := inv.first
  have ej := inv.joint
  rw [ii] at ei
  rw [jj] at ej
  push_cast at ei ej
  refine ⟨(x+y+1)^2/(x*y),?_,?_,?_⟩
  · change (i:F) = _
    rw [ei]; ring
  · change ((-i*j:ℤ):F) = _
    push_cast; rw [ei,ej]; field_simp
  · change ((i^2:ℤ):F) = _
    push_cast; rw [ei]; field_simp

theorem global_exclusion (d : CKW.Degrees a b c) (p : Exceptional a b c x y)
    (inv : Invariants (b-a) I J K D x y) (hi : IntegralInvariants a b c I J K) : False := by
  have ns := first_exclusion d p inv hi
  have hx := p.hx
  have hy := p.hy
  obtain ⟨i,ii⟩ := hi.first
  have ni : i ≠ 0 := by
    intro z
    have h := inv.first
    rw [ii,z] at h
    exact (div_ne_zero (pow_ne_zero 3 ns) (mul_ne_zero hx hy)) (by simpa using h.symm)
  rcases hi.joint with j|j
  · have h := main_scale p.toPoint inv ii (j:=0) (by simpa)
    rw [mul_zero] at h
    by_cases pos : 0 < i
    · exact (Rec.positive i pos a).ne' (h.zero p.za)
    by_cases small : -6 ≤ i
    · exact (Rec.inverse small (by omega)).exclude d p.toPoint h
    obtain ⟨t,u,v,w⟩ := h
    change (i:F) = _ at u
    change ((0:ℤ):F) = _ at v
    change ((i^2:ℤ):F) = _ at w
    have h' : Rec.Represents ⟨-i,0,-(-i)^2⟩ x y := by
      refine ⟨-t,?_,?_,?_⟩
      · change ((-i:ℤ):F) = _
        push_cast; rw [u]; ring
      · change ((0:ℤ):F) = _
        rw [v]; ring
      · change ((-(-i)^2:ℤ):F) = _
        rw [neg_sq,Int.cast_neg,w]; ring
    exact (Rec.large (-i) (by omega) a).ne' (h'.zero p.za)
  · have ik : I*K = 8 := by
      have hj := inv.joint
      rw [j] at hj
      apply Rat.cast_injective (α:=F)
      push_cast at hj ⊢
      rw [inv.first,inv.second]
      calc
        _ = ((x+y+1)*(x*y+x+y)/(x*y))^3 := by field_simp
        _ = 8 := by rw [← hj]; norm_num
    have intK : ∃ k : ℤ, K = k := by
      rcases hi.exception with z|⟨eq,_,_⟩
      · exact z
      have e := p.za
      rw [eq,S,pow_one,pow_one] at e
      exact (ns (by linear_combination e)).elim
    obtain ⟨k,hk⟩ := intK
    have dv : i ∣ 8 := by
      rw [ii,hk] at ik
      exact ⟨k,by exact_mod_cast ik.symm⟩
    apply (Rec.joint dv).exclude d p.toPoint
    rw [show -2*i = -i*2 by ring]
    exact main_scale p.toPoint inv ii (j:=2) (by simpa)

theorem of_uniqueness (d : CKW.Degrees a b c) (h : UniqueAtTwo a b c) :
    NoExceptions a b c := by
  intro x y p
  obtain ⟨_,_,_,_,inv⟩ := descend h p
  exact global_exclusion d p inv ((realize p inv).integral d)

theorem odd_noExceptions (d : CKW.Degrees a b c) (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    NoExceptions a b c := by
  apply of_uniqueness d
  refine at_two ?_ (odd_units d ha hb)
  intro R k _ _ _ D _ _ _ F _ f hf
  exact D.odd_values d ha hb hc f hf

theorem iff_listed (d : CKW.Degrees a b c) (h : NoExceptions a b c)
    {x y z : ℂ} (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (x^a+y^a+z^a=0 ∧ x^b+y^b+z^b=0 ∧ x^c+y^c+z^c=0) ↔ Listed a b c x y z := by
  have bp := d.ap.trans d.ab
  exact ⟨fun ⟨e1,e2,e3⟩ ↦ classify d h nz e1 e2 e3,
    fun l ↦ ⟨l.zero d.ap (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
      l.zero bp (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
      l.zero (bp.trans d.bc) (dvd_mul_left _ _)⟩⟩

/-- The full projective classification for all three odd exponents. -/
theorem conjecture12_odd (d : CKW.Degrees a b c) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    {x y z : ℂ} (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (x^a+y^a+z^a=0 ∧ x^b+y^b+z^b=0 ∧ x^c+y^c+z^c=0) ↔ Listed a b c x y z :=
  iff_listed d (odd_noExceptions d ha hb hc) nz
end MSW
