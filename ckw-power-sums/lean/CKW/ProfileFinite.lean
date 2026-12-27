module

public import CKW.Profile
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
noncomputable section
namespace CKW.Profile
open Polynomial

variable {F : Type*} [Field F] [CharP F 3] {a b : ℕ}

/-- Eliminating the second variable gives a polynomial whose coefficient
at degree a is a signed copy of b when 0 < a < b. -/
private theorem two_finite_lt (ha : 0<a) (hab : a<b) (hb : ¬ 3 ∣ b) :
    {p : F × F | 1+p.1^a+p.2^a=0 ∧ 1+p.1^b+p.2^b=0}.Finite := by
  let f (i j : ℕ) := expand F i ((-(1+X))^j)
  let P := f a b - f b a
  have ha' : (f a b).coeff a ≠ 0 := by
    have eq := coeff_expand_mul ha ((-(1+X):F[X])^b) 1
    rw [one_mul] at eq
    rw [show f a b = _ from rfl, eq, neg_pow, show (-1:F[X])^b = C ((-1:F)^b) by simp,
      coeff_C_mul,coeff_one_add_X_pow,Nat.choose_one_right]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mt (CharP.cast_eq_zero_iff F 3 b).mp hb)
  have hb' : (f b a).coeff a = 0 := by
    rw [show f b a = _ from rfl,coeff_expand (ha.trans hab),
      ite_eq_right (Nat.not_dvd_of_pos_of_lt ha hab)]
  have np : P ≠ 0 := by
    intro h
    apply ha'
    rw [show f a b = f b a from sub_eq_zero.mp h,hb']
  have root (x y : F) (h : 1+x^a+y^a=0) (g : 1+x^b+y^b=0) : P.IsRoot x := by
    have e (i j : ℕ) : eval x (f i j) = (-(1+x^i))^j := by simp [f]
    rw [IsRoot,show P=f a b - f b a by rfl,eval_sub,e,e,
      show -(1+x^a) = y^a by linear_combination -h,
      show -(1+x^b) = y^b by linear_combination -g,
      pow_right_comm,sub_self]
  have s := finite_setOfPred_isRoot np
  apply (s.prod s).subset
  rintro ⟨x,y⟩ ⟨h,g⟩
  exact ⟨root x y h g,root y x (by linear_combination h) (by linear_combination g)⟩

/-- Both coordinates of every solution are constrained to a finite list. -/
theorem two_finite (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) (hne : a ≠ b) :
    {p : F × F | 1+p.1^a+p.2^a=0 ∧ 1+p.1^b+p.2^b=0}.Finite := by
  rcases lt_or_gt_of_ne hne with ab|ba
  · exact two_finite_lt (by omega) ab hb
  · simpa [and_comm] using (two_finite_lt (F:=F) (by omega) ba ha)

/-- The finite test remains finite over an arbitrary field of characteristic three. -/
theorem finite_pairs {m d e l r : ℕ} (hm : ¬ 3 ∣ m) (hd : ¬ 3 ∣ d) :
    {p : F × F | ∃ h z, Entry m d e l r p.1 p.2 h z}.Finite := by
  by_cases h : m = d
  · apply Set.finite_empty.subset
    rintro p ⟨_,_,hp⟩
    exact (hp.dm h.symm).elim
  apply (two_finite hm hd h).subset
  rintro p ⟨_,_,hp⟩
  exact ⟨hp.sm,hp.sd⟩


/-- A residue outside the prime field fixed by the (r+1)st Frobenius. -/
theorem nonprime [IsAlgClosed F] (r : ℕ) (hr : 0<r) :
    ∃ a : F, a^(3*3^r)=a ∧ a^3≠a := by
  classical
  let L := 3*3^r-1
  have hq : 3 ≤ 3^r := Nat.pow_le_pow_right (n:=3) (by decide) hr
  have hp : 2<L := by unfold L; omega
  have hl : ¬ 3 ∣ L := by unfold L; omega
  let p (i : ℕ) : F[X] := X^i-C 1
  have card (i : ℕ) (hi : ¬3 ∣ i) : Fintype.card ((p i).rootSet F) = i := by
    rw [card_rootSet_eq_natDegree (separable_X_pow_sub_C' 3 i (1:F) hi one_ne_zero)
      (IsAlgClosed.splits_domain _),natDegree_X_pow_sub_C]
  have diff : ¬ (p L).rootSet F ⊆ (p 2).rootSet F := by
    intro hs
    have h := Set.card_le_card hs
    rw [card L hl, card 2 (by decide)] at h
    exact hp.not_ge h
  obtain ⟨a,ha,hb⟩ := Set.not_subset.mp diff
  have ha' : a^L = 1 := by simpa [p,sub_eq_zero] using (mem_rootSet.mp ha).2
  have na : a ≠ 0 := fun h => by rw [h,zero_pow (by omega)] at ha'; exact zero_ne_one ha'
  refine ⟨a,by rw [show 3*3^r=L+1 by unfold L;omega,pow_succ,ha',one_mul],?_⟩
  intro eq
  have sq : a^2 = 1 := mul_right_cancel₀ na (by rw [one_mul,← pow_succ];exact eq)
  apply hb
  rw [mem_rootSet]
  exact ⟨fun h => by have := congrArg natDegree h; unfold p at this; rw [natDegree_X_pow_sub_C,natDegree_zero] at this; omega,
    by simp [p,sq]⟩

end CKW.Profile
