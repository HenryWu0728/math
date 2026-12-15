import Layers
namespace TraceIndex
variable {S : Semigroup} {q a b d n p h e t i j x y z w r : Nat}

theorem zero_class (S : Semigroup) (i : Nat) : Minimal S i 0 := by
  refine ⟨power_zero S i,?_⟩
  rintro ⟨u,v,_,hv,he⟩
  have := hv.2
  omega

theorem torsion_zero : ¬ TorsionExp S 0 x := by
  rintro ⟨⟨⟨t,k,ht,hk,eq⟩,hn⟩,j,_,no⟩
  cases ht
  by_cases h : k=0
  · rw [show x=0 by omega] at no; exact no (zero_class _ _)
  exact hn ⟨0,k,power_zero _ _,⟨hk,by omega⟩,eq⟩

def TorsionLaw (S : Semigroup) (t : Nat) :=
  ∀ i, Count (TorsionExp S i) (if 1≤i ∧ i≤t then 1 else 0)

theorem torsion_count (u : Nat)
    (cut : ∀ x, TorsionExp S i x ↔ 1≤i ∧ i≤t ∧ x=u) :
    Count (TorsionExp S i) (if 1≤i ∧ i≤t then 1 else 0) := by
  split
  · next h => exact ⟨[u],by simp,rfl,fun x => by simp [cut,h.1,h.2]⟩
  next h =>
    refine ⟨[],by simp,rfl,?_⟩
    intro x
    rw [cut]
    exact ⟨fun m => False.elim (nomatch m), fun k => False.elim (h ⟨k.1,k.2.1⟩)⟩

theorem torsion_fixed_law (a0 : 0<a) (bal : z+d*a=(a-1)*d+(n-1)*a)
    (all : ∀ j x, 1≤j → (Minimal S j x ↔ Line d (min j (fixedRho a n d)) x ∨
      ((n ≤ d+1 ∨ j < (n-1)*q+3) ∧ x=z))) :
    TorsionLaw S (if n≤d+1 then 0 else (n-1)*q+2) := by
  intro i
  apply torsion_count z
  intro x
  cases i with
  | zero => simp [torsion_zero]
  | succ i =>
    rw [fixed_torsion (by omega) bal a0 all]
    split <;> omega

theorem torsion_moving_law (dp : 0<d) (dz : 2*d<z)
    (all : ∀ j x, 1≤j → (Minimal S j x ↔ Line d (min j (a-1)) x ∨
      (j ≤ t ∧ x=z+(j-1)*d))) : TorsionLaw S t := by
  intro i
  apply torsion_count (z+(i-1)*d)
  intro x
  cases i with
  | zero => simp [torsion_zero]
  | succ i =>
    rw [moving_torsion (by omega) dp dz all]
    omega

theorem torsion_two_law (all : ∀ j x, Minimal S j x ↔ Line d (min j r) x) :
    TorsionLaw S 0 := by
  intro i
  apply torsion_count 0
  intro x
  exact ⟨fun h => False.elim (two_free all h),fun h => by omega⟩

theorem TorsionLaw.free (h : TorsionLaw S t) :
    (∀ i x, ¬ TorsionExp S i x) ↔ t=0 := by
  constructor
  · intro hn
    obtain ⟨A,_,ea,ma⟩ := h 1
    cases A with
    | nil => rw [List.length_nil] at ea; split at ea <;> omega
    | cons x l => exact False.elim (hn 1 x ((ma x).mp (.head _)))
  rintro rfl i x hx
  obtain ⟨A,_,ea,ma⟩ := h i
  have hm := (ma _).mpr hx
  rw [if_neg (by omega : ¬ (1≤i ∧ i≤0))] at ea
  cases A with
  | nil => exact nomatch hm
  | cons _ _ => rw [List.length_cons] at ea; omega

theorem stable_unique (hr : FirstStable S r) (ht : FirstStable S t) : r=t :=
  Nat.le_antisymm ((hr t).mp ((ht t).mpr (by omega))) ((ht r).mp ((hr r).mpr (by omega)))

theorem translate_three (hq : 2≤q) (h : Classified3 S q) (he : LeastPos S e) :
    Translate S q e := by
  obtain ⟨⟨G,nd,lg,mg⟩,idx,ct⟩ := h
  obtain ⟨_,hc,_,_,tr,_⟩ := numerical_main idx hq (G:=G) ⟨nd,mg⟩ lg
  exact (tr e he).mp (count_unique hc ct)

theorem translate_principal (tr : Translate S q e) : Principal S e := by
  intro t ht
  obtain ⟨y,hy,ey⟩ := (tr _).mp ht
  exact ⟨y,⟨_,hy⟩,ey⟩

theorem translate_deep (tr : Translate S q e) :
    Deep S (e+x) ↔ Extended S x := by
  rw [deep_set]
  have pr := translate_principal tr
  constructor
  · rintro ⟨u,v,hu,hv,eq⟩
    obtain ⟨y,hy,ey⟩ := pr _ hu
    rw [show x=v+y by omega]
    exact extended_add hv hy
  exact fun hx => ⟨_,_,(translate_least tr).1,hx,rfl⟩

theorem kernel_q (tr : Translate S q e) :
    (Atom S (e+x) ∧ Deep S (e+x)) ↔ TorsionExp S q x := by
  rw [torsion_iff,translate_deep tr,translate_atoms tr]
  simp

end TraceIndex
