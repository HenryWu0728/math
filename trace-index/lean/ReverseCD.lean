import ReverseAB
namespace TraceIndex

variable {S : Semigroup} {q a b d p l m u L : Nat}

theorem reverse_offsets (r : Plus S q a d b p) (hq : 2 ≤ q)
    (big : p*q+1<a) (sz : a=cap q p m+3) (el : l+1=L*p)
    (em : m=l+u) (hu : 1 ≤ u) (le : u ≤ p) :
    S.F=m*a+(a-1)*d ∧
      ((u=p ∧ Two S d) ∨ (u<p ∧ Three S d (extra u q a d))) := by
  obtain ⟨k,lo,hi,top⟩ := top_level r hq big
  have hp := r.pos
  have hp' : 0 < p := by omega
  have eq : k=m := by
    have rg := (cap_range (q := q) (l := m) hp').1
    by_cases h : k < m
    · have := cap_mono (q := q) hp' (show k+1 ≤ m from h); omega
    by_cases h' : m < k
    · have := cap_mono (q := q) hp' (show m+1 ≤ k from h'); omega
    omega
  subst k
  have pq := Nat.mul_le_mul_right q hp
  rw [Nat.two_mul] at pq
  have pe : Peak q a p m (a-2) := ⟨by omega,by omega,by omega,by omega,by omega⟩
  have hf := (plus_pf r).mpr ⟨_,_,pe,rfl⟩
  have hd : B S d := ⟨_,hf,by rw [Nat.add_assoc,← Nat.succ_mul,
    show (a-2).succ=a-1 by omega,← top]⟩
  exact ⟨top,plus_offsets r hq hd sz top el em hu le⟩

theorem plus_run (r : Plus S q a d b p) (hq : 2 ≤ q)
    (big : p*q+1<a) (sm : Simple S d) : Index S q := by
  have hp := r.pos
  have pq := Nat.mul_le_mul_right q hp
  rw [Nat.two_mul] at pq
  have gap : ¬ S.H (a+(q+1)*d) := by
    rw [← Nat.one_mul a,plus_membership r (by omega : q+1<a),cap,Nat.one_mul,
      Nat.div_eq_of_lt (by omega : 1<p)]; omega
  have mul := Nat.mul_le_mul_right a hp
  rw [Nat.two_mul] at mul
  have bigb : a < b+d := by rw [r.eq]; omega
  apply index_from_runs hq r.layout sm gap (fun _ => no_left r.layout r.dPos bigb)
  let j := p*q+1-q
  refine ⟨p*a+j*d,q,?_,by omega,?_⟩
  · intro i hi
    have pos := r.aPos
    refine ⟨?_,by omega⟩
    rw [Nat.add_assoc,← Nat.add_mul]
    apply plus_realize r
    unfold j cap
    rw [Nat.div_self (by omega : 0<p)]
    omega
  · rw [r.eq,Nat.add_assoc,← Nat.add_mul,show j+q=p*q+1 by unfold j; omega]

theorem reverse_C (r : Plus S q a d b p) (hq : 2 ≤ q)
    (ea : a=2*((p-1)*q+2)) :
    Index S q ∧ Simple S d ∧ Table S q a d b := by
  have hp := r.pos
  have hp' : 0 < p := by omega
  let m := (p-1)+(p-1)
  have ep : (p-1)*q+q=p*q := by rw [← Nat.succ_mul,show (p-1).succ=p by omega]
  have pq := Nat.mul_le_mul_right q hp
  rw [Nat.two_mul] at pq
  have big : p*q+1<a := by omega
  have dm := div_unique hp' (m := m) (L := 1)
    (by unfold m; rw [Nat.one_mul]; omega)
    (by unfold m; rw [Nat.two_mul]; omega)
  have sz : a=cap q p m+3 := by
    unfold cap
    rw [dm,show m*q=(p-1)*q+(p-1)*q by unfold m; rw [Nat.add_mul]]
    omega
  obtain ⟨top,hs⟩ := reverse_offsets r hq big sz (L := 1) (l := p-1)
    (u := p-1) (by rw [Nat.one_mul]; omega) rfl (by omega) (by omega)
  rcases hs with ⟨he,_⟩|⟨_,ht⟩
  · omega
  let z := extra (p-1) q a d
  have hz : S.F+d=z+z := by
    unfold z extra
    rw [top,Nat.add_assoc,← Nat.succ_mul,show (a-1).succ=a by omega]
    have em : m*a=(p-1)*a+(p-1)*a := by unfold m; rw [Nat.add_mul]
    have ed : a*d=2*(((p-1)*q+2)*d) := by rw [ea,Nat.mul_assoc]
    omega
  obtain ⟨f,hf,ef⟩ := (ht z).mpr (.inr (.inr rfl))
  have sm := three_simple ht r.dPos (.inr ⟨f,pf_preserves hf,by change z=d+f; omega⟩)
  exact ⟨plus_run r hq big sm,sm,.C hp r.eq ea ht⟩

theorem reverse_D (r : Plus S q a d b p) (hq : 2 ≤ q)
    (hL : 1 ≤ L) (ea : a=L*(p*q+1)+(p-1)*q+3) :
    Index S q ∧ Simple S d ∧ Table S q a d b := by
  have hp := r.pos
  have hp' : 0 < p := by omega
  have hmul := Nat.mul_le_mul_right (p*q+1) hL
  rw [Nat.one_mul] at hmul
  have big : p*q+1<a := by omega
  let m := L*p+(p-1)
  have dm := div_unique hp' (m := m) (L := L) (by unfold m; omega)
    (by unfold m; rw [Nat.succ_mul]; omega)
  have sz : a=cap q p m+3 := by
    unfold cap
    rw [dm,show m*q=L*(p*q)+(p-1)*q by unfold m; rw [Nat.add_mul,Nat.mul_assoc]]
    rw [Nat.mul_add,Nat.mul_one] at ea
    omega
  have hl := Nat.mul_pos hL hp'
  obtain ⟨_,hs⟩ := reverse_offsets r hq big sz (L := L) (l := L*p-1)
    (u := p) (by omega) (by unfold m; omega) (by omega) (by omega)
  rcases hs with ⟨_,ht⟩|⟨he,_⟩
  · have sm := binary_simple ht r.dPos
    exact ⟨plus_run r hq big sm,sm,.D hp hL r.eq ea ht⟩
  omega

end TraceIndex
