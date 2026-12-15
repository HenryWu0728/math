import Classification
namespace TraceIndex

variable {S : Semigroup} {q g a d b n i j t k u v w x y z : Nat}

def Power (S : Semigroup) (j x : Nat) :=
  ∃ t h, SumB S j t ∧ S.H h ∧ x=t+h

def Minimal (S : Semigroup) (j x : Nat) :=
  Power S j x ∧ ¬ ∃ y h, Power S j y ∧ M S h ∧ x=y+h

def Count (P : Nat → Prop) (n : Nat) :=
  ∃ A : List Nat, A.Nodup ∧ A.length=n ∧ ∀ x, x ∈ A ↔ P x

def Translate (S : Semigroup) (j e : Nat) :=
  ∀ x, M S x ↔ ∃ y, Power S j y ∧ x=e+y

theorem power_of_sum (h : SumB S j x) : Power S j x :=
  ⟨x,0,h,S.zero,rfl⟩

theorem power_zero (S : Semigroup) (j : Nat) : Power S j 0 :=
  power_of_sum (pad .nil (Nat.zero_le _))

theorem power_add (hx : Power S j x) (hy : S.H y) : Power S j (x+y) := by
  obtain ⟨t,h,ht,hh,rfl⟩ := hx
  exact ⟨_,_,ht,S.add hh hy,Nat.add_assoc _ _ _⟩

theorem power_product (hx : Power S i x) (hy : Power S j y) :
    Power S (i+j) (x+y) := by
  obtain ⟨t,h,ht,hh,rfl⟩ := hx
  obtain ⟨u,k,hu,hk,rfl⟩ := hy
  exact ⟨_,_,join ht hu,S.add hh hk,by omega⟩

theorem moved_mem (p : Progression S q g a d) (hx : Power S j x)
    (hj : j ≤ q) : M S (a+x) := by
  obtain ⟨t,h,ht,hh,rfl⟩ := hx
  have pos := p.witness.positive
  rw [← Nat.add_assoc]
  exact ⟨S.add (p.witness.start.2 _ (pad ht hj)) hh,by omega⟩

theorem minimal_from_atom (p : Progression S q g a d) (hx : SumB S j x)
    (ht : SumB S k t) (hjk : j+k ≤ q) (hat : Atom S (a+(x+t))) :
    Minimal S j x := by
  refine ⟨power_of_sum hx,?_⟩
  rintro ⟨u,v,hu,hv,he⟩
  have hm := moved_mem p (power_product hu (power_of_sum ht)) hjk
  exact hat.2 _ _ hm hv (by omega)

theorem minimal_line (p : Progression S q g a d) (hj : j ≤ q)
    (hi : i ≤ j) : Minimal S j (i*d) := by
  apply minimal_from_atom p (pad (repeatStep p.step i) hi) SumB.nil hj
  exact p.atoms i (by omega)

def Line (d j x : Nat) := ∃ i, i ≤ j ∧ x=i*d

theorem fixed_reduce (hz : Three S d z) (mix : S.H (z+d))
    (pair : ∃ y, S.H y ∧ z+z=2*d+y)
    (ht : SumB S j t) :
    ∃ u h, (Line d j u ∨ (0 < j ∧ u=z)) ∧ S.H h ∧ t=u+h := by
  induction ht with
  | nil => exact ⟨0,0,.inl ⟨0,by omega,by simp⟩,S.zero,rfl⟩
  | @cons j t b hb _ ih =>
    obtain ⟨u,h,hu,hh,he⟩ := ih
    rcases hu with ⟨i,hi,rfl⟩ | ⟨hj,hu⟩
    · rcases (hz b).mp hb with h0|hd|hz'
      · exact ⟨_,_,.inl ⟨i,by omega,rfl⟩,hh,by omega⟩
      · exact ⟨_,_,.inl ⟨i+1,by omega,rfl⟩,hh,by rw [Nat.succ_mul]; omega⟩
      cases i with
      | zero =>
        rw [Nat.zero_mul] at he
        exact ⟨z,h,.inr ⟨by omega,rfl⟩,hh,by omega⟩
      | succ i =>
        rw [Nat.succ_mul] at he
        exact ⟨_,_,.inl ⟨i,by omega,rfl⟩,S.add mix hh,by omega⟩
    · rcases (hz b).mp hb with h0|hd|hz'
      · exact ⟨z,h,.inr ⟨by omega,rfl⟩,hh,by omega⟩
      · exact ⟨_,_,.inl ⟨0,by omega,rfl⟩,S.add mix hh,by rw [Nat.zero_mul]; omega⟩
      obtain ⟨y,hy,ey⟩ := pair
      exact ⟨_,_,.inl ⟨2,by omega,rfl⟩,S.add hy hh,by omega⟩

theorem moving_reduce (hz : Three S d z) (mix : S.H (z+z))
    (pair : ∃ y, S.H y ∧ z=2*d+y)
    (ht : SumB S j t) :
    ∃ u h, (Line d j u ∨ (0 < j ∧ u=z+(j-1)*d)) ∧ S.H h ∧ t=u+h := by
  obtain ⟨y,hy,ey⟩ := pair
  induction ht with
  | nil => exact ⟨0,0,.inl ⟨0,by omega,by simp⟩,S.zero,rfl⟩
  | @cons j t b hb _ ih =>
    obtain ⟨u,h,hu,hh,he⟩ := ih
    rcases hu with ⟨i,hi,rfl⟩ | ⟨hj,ez⟩
    · rcases (hz b).mp hb with h0|hd|hz'
      · exact ⟨_,_,.inl ⟨i,by omega,rfl⟩,hh,by omega⟩
      · exact ⟨_,_,.inl ⟨i+1,by omega,rfl⟩,hh,by rw [Nat.succ_mul]; omega⟩
      by_cases e : i=j
      · subst i
        exact ⟨_,h,.inr ⟨by omega,rfl⟩,hh,by simp; omega⟩
      exact ⟨_,_,.inl ⟨i+2,by omega,rfl⟩,S.add hy hh,by rw [Nat.add_mul]; omega⟩
    · have ej : (j-1)*d+d=j*d := by rw [← Nat.succ_mul,show (j-1).succ=j by omega]
      rcases (hz b).mp hb with h0|hd|hz'
      · exact ⟨_,_,.inl ⟨j+1,by omega,rfl⟩,S.add hy hh,by rw [Nat.succ_mul]; omega⟩
      · exact ⟨_,h,.inr ⟨by omega,rfl⟩,hh,by simp; omega⟩
      exact ⟨_,_,.inl ⟨j-1,by omega,rfl⟩,S.add mix hh,by omega⟩

theorem pure_iff (p : Progression S q g a d) (ht : Two S d) (hj : j ≤ q) :
    Minimal S j x ↔ Line d j x := by
  constructor
  · rintro ⟨⟨t,h,hs,hh,he⟩,hm⟩
    obtain ⟨i,hi,ei⟩ := binary_sums ht hs
    by_cases hz : h=0
    · exact ⟨i,hi,by omega⟩
    exact False.elim (hm ⟨_,_,power_of_sum hs,⟨hh,by omega⟩,he⟩)
  rintro ⟨i,hi,rfl⟩
  exact minimal_line p hj hi

theorem exceptional_iff (p : Progression S q g a d) (hj : j ≤ q)
    (minz : Minimal S j z)
    (red : ∀ t, SumB S j t → ∃ u h, (Line d j u ∨ (0 < j ∧ u=z)) ∧ S.H h ∧ t=u+h) :
    Minimal S j x ↔ Line d j x ∨ x=z := by
  constructor
  · rintro ⟨⟨t,h,hs,hh,he⟩,hm⟩
    obtain ⟨u,v,hu,hv,et⟩ := red t hs
    have low : Minimal S j u := by
      rcases hu with ⟨i,hi,rfl⟩|⟨_,rfl⟩
      · exact minimal_line p hj hi
      exact minz
    by_cases eq : x=u
    · rw [eq]
      exact hu.imp_right And.right
    exact False.elim (hm ⟨_,_,low.1,⟨S.add hv hh,by omega⟩,by omega⟩)
  rintro (⟨i,hi,rfl⟩|rfl)
  · exact minimal_line p hj hi
  exact minz

theorem fixed_iff (p : Progression S q g a d) (hj : j ≤ q) (pos : 1 ≤ j)
    (hz : Three S d z) (atom : Atom S (a+z))
    (mix : S.H (z+d)) (pair : ∃ y, S.H y ∧ z+z=2*d+y) :
    Minimal S j x ↔ Line d j x ∨ x=z := by
  have hs : SumB S j z := pad (.cons ((hz z).mpr (.inr (.inr rfl))) .nil) pos
  exact exceptional_iff p hj (minimal_from_atom p hs .nil hj atom)
    (fun _ ht => fixed_reduce hz mix pair ht)

theorem moving_iff (p : Progression S q g a d) (hj : j ≤ q) (pos : 1 ≤ j)
    (hz : Three S d z) (atom : Atom S (a+(z+(q-1)*d)))
    (mix : S.H (z+z)) (pair : ∃ y, S.H y ∧ z=2*d+y) :
    Minimal S j x ↔ Line d j x ∨ x=z+(j-1)*d := by
  have hs : SumB S j (z+(j-1)*d) := pad
    (.cons ((hz z).mpr (.inr (.inr rfl))) (repeatStep p.step (j-1))) (by omega)
  apply exceptional_iff p hj _ (fun _ ht => moving_reduce hz mix pair ht)
  apply minimal_from_atom p hs (repeatStep p.step (q-j)) (by omega)
  rw [Nat.add_assoc z,← Nat.add_mul,show j-1+(q-j)=q-1 by omega]
  exact atom

def lineList (d j : Nat) := (List.range (j+1)).map (fun i => i*d)

theorem in_list : x ∈ lineList d j ↔ Line d j x := by
  simp only [lineList,List.mem_map,List.mem_range,Line]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,by omega,h.symm⟩
  rintro ⟨i,hi,h⟩
  exact ⟨i,by omega,h.symm⟩

theorem nodup_line (dp : 0 < d) : (lineList d j).Nodup := by
  suffices ∀ l : List Nat, l.Nodup → (l.map (fun i => i*d)).Nodup from
    this _ (by apply List.nodup_range)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro h
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hl⟩
    intro h'
    obtain ⟨k,hk,he⟩ := List.mem_map.mp h'
    exact hn ((Nat.eq_of_mul_eq_mul_right dp he) ▸ hk)

theorem count_pure (dp : 0<d) (he : ∀ x, Minimal S j x ↔ Line d j x) :
    Count (Minimal S j) (j+1) :=
  ⟨lineList d j,nodup_line dp,by simp [lineList],fun x => in_list.trans (he x).symm⟩

theorem count_extra (dp : 0<d) (he : ∀ x, Minimal S j x ↔ Line d j x ∨ x=z)
    (hz : ¬ Line d j z) : Count (Minimal S j) (j+2) := by
  refine ⟨z :: lineList d j,List.nodup_cons.mpr ⟨fun h => hz (in_list.mp h),nodup_line dp⟩,
    by simp [lineList],?_⟩
  intro x
  rw [List.mem_cons,in_list,he,or_comm]

end TraceIndex
