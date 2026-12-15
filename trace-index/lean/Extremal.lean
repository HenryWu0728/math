import Figure
namespace TraceIndex
variable {S : Semigroup} {q a d e f g l j k x y z : Nat} {G : List Nat}

theorem extremal_AP (p : Progression S q g a d) (h : Count (Atom S) (q+1)) :
    Arithmetic S a d (q+1) := by
  have sub : ∀ x, InAP a d (q+1) x → Atom S x := by
    rintro x ⟨i,hi,rfl⟩
    exact p.atoms _ (by omega)
  obtain ⟨A,_,lg,ma⟩ := count_diff h (count_ap _ _ p.pos) sub
  intro x
  refine ⟨?_,sub x⟩
  intro hx
  by_cases mem : InAP a d (q+1) x
  · exact mem
  have hm := (ma x).mpr ⟨hx,mem⟩
  cases A with
  | nil => exact nomatch hm
  | cons t l => rw [List.length_cons] at lg; omega

theorem ar_offsets (ar : Arithmetic S e d (q+1)) (hq : 2≤q) (he : q+1<e)
    (lo : l*q < e-1) (hi : e-1 ≤ (l+1)*q) :
    B S x ↔ ∃ i, i+l*q+2≤e ∧ x=i*d := by
  have pf := fun y => ar_pf (x:=y) ar (by omega : 1≤q) (by omega) lo hi
  obtain ⟨i,_,li,ei⟩ := (pf _).mp (frob (S:=S))
  have up := pf_le ((pf _).mpr ⟨e-1,by omega,by omega,rfl⟩)
  have := Nat.mul_le_mul_right d (show i≤e-1 by omega)
  have top : S.F=l*e+(e-1)*d := by omega
  constructor
  · rintro ⟨t,ht,eq⟩
    obtain ⟨k,lk,hk,ek⟩ := (pf t).mp ht
    have ed : k*d+(e-1-k)*d=(e-1)*d := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    exact ⟨e-1-k,by omega,by omega⟩
  rintro ⟨m,lm,rfl⟩
  exact ⟨_,(pf _).mpr ⟨e-1-m,by omega,by omega,rfl⟩,by
    rw [Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel (by omega)]; omega⟩

theorem extremal_index (hq : 2≤q) (he : LeastPos S e) (hg : Atoms S G)
    (len : G.length=q+1) :
    Index S q ↔ ∃ d l, 0<d ∧ Arithmetic S e d (q+1) ∧ q+1<e ∧
      e=l*q+3 ∧ Two S d := by
  constructor
  · intro idx
    obtain ⟨g,a,d,p⟩ := least_missing idx (by omega) hg (by omega)
    have ar := extremal_AP p ⟨G,hg.1,len,hg.2⟩
    have ae := he.2 _ (ap_atom p)
    have hat : Atom S e := by
      refine ⟨he.1,?_⟩
      intro x y hx hy
      have := he.2 _ hx
      have := hy.2
      omega
    obtain ⟨i,hi,ei⟩ := (ar e).mp hat
    have eq : a=e := by omega
    subst a
    have gt := multiplicity_bound he idx hq hg
    have bound := Nat.mul_le_mul_left e (show 1≤q by omega)
    rw [Nat.mul_one] at bound
    obtain ⟨k,hk,leastK⟩ := least (P := fun k => e-1≤k*q) (x:=e) (by omega)
    cases k with
    | zero => rw [Nat.zero_mul] at hk; omega
    | succ l =>
      have lo : l*q < e-1 := Nat.lt_of_not_ge (fun h => by have := leastK _ h; omega)
      have offs := fun x => ar_offsets (x:=x) ar hq (by omega) lo hk
      obtain ⟨j,lj,ej⟩ := (offs d).mp p.step
      have dp := p.pos
      have j1 := Nat.eq_of_mul_eq_mul_right dp (show 1*d=j*d by simpa using ej)
      have small : e≤l*q+3 := Nat.le_of_not_gt (fun bad =>
        p.excluded 2 (by omega) (by omega) ((offs _).mpr ⟨2,by omega,rfl⟩))
      refine ⟨d,l,dp,ar,by omega,by omega,?_⟩
      intro t
      rw [offs]
      constructor
      · rintro ⟨u,hu,rfl⟩
        rcases (show u=0 ∨ u=1 by omega) with rfl|rfl <;> simp
      rintro (rfl|rfl)
      · exact ⟨0,by omega,by simp⟩
      exact ⟨1,by omega,by simp⟩
  rintro ⟨d,l,dp,ar,gt,_,two⟩
  have lay := ar_layout ar
  have run : Run S d q e := fun j hj => ((ar _).mpr ⟨j,by omega,rfl⟩).1
  apply index_from_runs hq lay (binary_simple two dp) _ _
    ⟨e,0,run,by omega,by simp⟩
  · intro bad
    have := (ar_membership (l:=1) ar gt).mp (by simpa using bad)
    rw [Nat.one_mul] at this; omega
  intro u hu
  have := he.2 _ hu; omega

theorem Edge.square_difference (E : Edge S q e f d) :
    (Power S 2 x ∧ ¬ Power S 1 x) ↔ x=2*d ∨ x=S.F := by
  have dp := E.dp
  have lt := E.last
  obtain ⟨w,hw,ew⟩ := E.diff
  constructor
  · rintro ⟨hp,hn⟩
    by_cases ex : Extended S x
    · rcases E.extended.mp ex with hm|eq|eq
      · exact False.elim (hn ⟨0,x,pad .nil (by omega),hm.1,by omega⟩)
      · exact False.elim (hn ⟨d,w,.cons E.step .nil,hw.1,by omega⟩)
      exact .inr eq
    have h := (E.base_iff (by omega : 1≤2)).mpr ⟨hp,ex⟩
    rcases (E.generators (by omega : 1≤2)).mp h with hb|⟨i,hi,le,ei⟩
    · exact False.elim (hn (power_of_sum (.cons hb .nil)))
    exact .inl (by rw [ei,show i=2 by omega])
  rintro (rfl|eq)
  · exact ⟨power_of_sum (repeatStep E.step 2),(E.new_point (by omega) (by omega)).1⟩
  exact ⟨⟨_,w,repeatStep E.step 2,hw.1,by omega⟩,
    fun h => canonical_dual.mp h ⟨0,S.zero,eq⟩⟩


theorem extremal_equivalence (hq : 2≤q) (he : LeastPos S e) (hg : Atoms S G)
    (len : G.length=q+1) :
    Index S q ↔ ∃ d l, 0<d ∧ Arithmetic S e d (q+1) ∧ q+1<e ∧ e=l*q+3 := by
  rw [extremal_index hq he hg len]
  constructor
  · rintro ⟨d,l,dp,ar,gt,eq,_⟩
    exact ⟨d,l,dp,ar,gt,eq⟩
  rintro ⟨d,l,dp,ar,gt,eq⟩
  refine ⟨d,l,dp,ar,gt,eq,?_⟩
  intro x
  rw [ar_offsets ar hq gt (by omega : l*q<e-1) (by rw [Nat.succ_mul]; omega)]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> simp
  rintro (rfl|rfl)
  · exact ⟨0,by omega,by simp⟩
  exact ⟨1,by omega,by simp⟩

end TraceIndex
