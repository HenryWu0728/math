import Equality
namespace TraceIndex
variable {S : Semigroup} {q a b d p n h z i j k x y r t : Nat}

/-- Torsion in the monomial basis: a class survives in degree i,
but multiplication by some power of the degree-one class of 1 kills it. -/
def TorsionExp (S : Semigroup) (i x : Nat) :=
  Minimal S i x ∧ ∃ j, i≤j ∧ ¬ Minimal S j x

theorem torsion_iff : TorsionExp S i x ↔ Minimal S i x ∧ Extended S x := by
  constructor
  · rintro ⟨hm,j,le,hn⟩
    refine ⟨hm,?_⟩
    by_cases h : ∃ y z, Power S j y ∧ M S z ∧ x=y+z
    · obtain ⟨y,z,hy,hz,ex⟩ := h
      exact ⟨_,_,hz,⟨j,hy⟩,by omega⟩
    exact False.elim (hn ⟨power_mono le hm.1,h⟩)
  rintro ⟨hm,u,v,hu,⟨j,hj⟩,he⟩
  exact ⟨hm,i+j,by omega,fun h => h.2 ⟨v,u,power_mono (by omega) hj,hu,by omega⟩⟩

theorem two_free (all : ∀ j x, Minimal S j x ↔ Line d (min j r) x) :
    ¬ TorsionExp S i x := by
  rintro ⟨hi,j,le,no⟩
  obtain ⟨k,hk,rfl⟩ := (all _ _).mp hi
  exact no ((all _ _).mpr ⟨k,by omega,rfl⟩)

theorem fixed_torsion (hi : 1 ≤ i) (ez : z+d*a=(a-1)*d+(n-1)*a) (pa : 0<a)
    (all : ∀ j x, 1≤j → (Minimal S j x ↔ Line d (min j (fixedRho a n d)) x ∨
        ((n ≤ d+1 ∨ j < (n-1)*q+3) ∧ x=z))) :
    TorsionExp S i x ↔ d+1<n ∧ i≤(n-1)*q+2 ∧ x=z := by
  constructor
  · rintro ⟨hm,j,hj,no⟩
    rcases (all _ _ hi).mp hm with ⟨k,hk,rfl⟩|⟨h,rfl⟩
    · exact False.elim (no ((all _ _ (by omega)).mpr (.inl ⟨k,by omega,rfl⟩)))
    by_cases le : n≤d+1
    · exact False.elim (no ((all _ _ (by omega)).mpr (.inr ⟨.inl le,rfl⟩)))
    exact ⟨by omega,by omega,rfl⟩
  rintro ⟨gt,le,rfl⟩
  refine ⟨(all _ _ hi).mpr (.inr ⟨.inr (by omega),rfl⟩),(n-1)*q+3,by omega,?_⟩
  intro hm
  rcases (all _ _ (by omega)).mp hm with ⟨k,hk,he⟩|⟨h,_⟩
  · unfold fixedRho at hk
    rw [if_neg (by omega : ¬n≤d+1)] at hk
    have hh := Nat.mul_le_mul_right d (by omega : k≤a-1)
    have lt := Nat.mul_lt_mul_of_pos_right (by omega : d<n-1) pa
    omega
  omega

theorem moving_torsion (hi : 1≤i) (dp : 0<d) (dz : 2*d<z)
    (all : ∀ j x, 1 ≤ j →
      (Minimal S j x ↔ Line d (min j (a-1)) x ∨ (j ≤ t ∧ x=z+(j-1)*d))) :
    TorsionExp S i x ↔ i ≤ t ∧ x=z+(i-1)*d := by
  constructor
  · rintro ⟨hm,j,hj,no⟩
    rcases (all _ _ hi).mp hm with ⟨k,hk,rfl⟩|h
    · exact False.elim (no ((all _ _ (by omega)).mpr (.inl ⟨k,by omega,rfl⟩)))
    exact h
  rintro ⟨ht,rfl⟩
  refine ⟨(all _ _ hi).mpr (.inr ⟨ht,rfl⟩),i+1,by omega,?_⟩
  intro hm
  rcases (all _ _ (by omega)).mp hm with ⟨k,hk,he⟩|⟨_,he⟩
  · have le := Nat.mul_le_mul_right d (by omega : k≤i+1)
    rw [Nat.succ_mul] at le
    have ei : (i-1)*d+d=i*d := by rw [← Nat.succ_mul,show (i-1).succ=i by omega]
    have heq : z ≤ 2*d := by omega
    omega
  rw [Nat.add_sub_cancel] at he
  have := Nat.mul_lt_mul_of_pos_right (show i-1<i by omega) dp
  omega

theorem edge_free (E : Edge S q a b d) (hi : 1 ≤ i) : ¬ TorsionExp S i x := by
  intro ht
  have h := torsion_iff.mp ht
  exact ((E.base_iff hi).mp h.1).2 h.2
end TraceIndex
