module

public import MSW.FiniteVal

@[expose] public section

noncomputable section
namespace MSW
open CKW

private lemma natural_of_pos {K : ℚ} (hp : 0 < K) (h : ∃ z : ℤ, K = z) :
    ∃ k : ℕ, K = k := by
  obtain ⟨z,rfl⟩ := h
  have hz : 0 < z := by exact_mod_cast hp
  refine ⟨z.toNat,?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hz.le).symm

/-- Restrictions in the vanishing-first-symmetric-function case.
We use the zero at b alone, after applying the finite-place integrality result. -/
theorem bound_K {F : Type*} [Field F] [CharZero F] {x y : F} {a b c : ℕ} {I J K D : ℚ}
    (d : CKW.Degrees a b c) (p : Exceptional a b c x y)
    (h : Invariants (b-a) I J K D x y) (hi : IntegralInvariants a b c I J K)
    (s : x+y+1=0) : K = 1/3 ∨ ∃ k : ℕ, k ∣ 60 ∧ K = k := by
  have ht : x*y+x+y ≠ 0 := by
    intro he
    apply p.nt
    refine ⟨3, by decide, ?_, ?_⟩
    · linear_combination (x-1)*((x+1)*s-he)
    · linear_combination (y-1)*((y+1)*s-he)
  have hb := d.ap.trans d.ab
  have hb' := d.ab
  have ha := d.ap
  obtain ⟨l,k,hl,he⟩ : ∃ l k : ℕ, l ≤ 2 ∧ 2*l+3*k=b := by
    by_cases h0 : b%3=0
    · exact ⟨0,b/3,by decide,by omega⟩
    by_cases h1 : b%3=1
    · exact ⟨2,b/3-1,by decide,by omega⟩
    · exact ⟨1,b/3,by decide,by omega⟩
  have hr := Trace.makeRelation p.hx p.hy ht s h.second p.zb hb hl he
  have hp := Trace.relationPos hl he hr
  by_cases h0 : l = 0
  · subst l
    obtain ⟨z,hz⟩ := natural_of_pos (show 0 < 3*K by positivity) hi.second
    have hd := Trace.thirdsBound he hr hz
    have hz' := Nat.le_of_dvd (show 0 < 9 by decide) hd
    have hh : z = 1 ∨ z = 3 ∨ z = 9 := by interval_cases z <;> norm_num at *
    rcases hh with rfl | rfl | rfl
    · left; norm_num at hz; linarith
    · exact Or.inr ⟨1,by decide,by norm_num at hz ⊢; linarith⟩
    · exact Or.inr ⟨3,by decide,by norm_num at hz ⊢; linarith⟩
  · have hu : ∃ z : ℤ, K = z := by
      rcases hi.exception with hu|⟨_,hd,_⟩
      · exact hu
      · omega
    obtain ⟨z,hz⟩ := natural_of_pos hp hu
    exact Or.inr ⟨z,Trace.unitsBound (by omega : l=1 ∨ l=2) he hr hz,hz⟩

end MSW
