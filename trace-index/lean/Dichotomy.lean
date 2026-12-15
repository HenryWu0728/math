import TraceIndex

namespace TraceIndex

variable {S : Semigroup} {q g a d b x m n i j k : Nat}

def Layout (S : Semigroup) (q a d b : Nat) :=
  ∀ y, Atom S y ↔ InAP a d (q+1) y ∨ y = b

/-- Exact coordinates below the exceptional atom. -/
theorem below (L : Layout S q a d b) (hx : M S x) (lt : x < b) :
    ∃ n i, i ≤ (n+1)*q ∧ x = (n+1)*a+i*d := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hs : ∃ u v, M S u ∧ M S v ∧ x = u+v
    · obtain ⟨u,v,hu,hv,he⟩ := hs
      have pu := hu.2
      have pv := hv.2
      obtain ⟨n,i,hi,ei⟩ := ih u (by omega) hu (by omega)
      obtain ⟨m,j,hj,ej⟩ := ih v (by omega) hv (by omega)
      refine ⟨n+1+m,i+j,?_,?_⟩
      · rw [Nat.add_assoc (n+1), Nat.add_mul]; omega
      · rw [Nat.add_assoc (n+1), Nat.add_mul,Nat.add_mul i j]; omega
    have ha : Atom S x := ⟨hx,fun u v hu hv he => hs ⟨u,v,hu,hv,he⟩⟩
    rcases (L x).mp ha with ⟨i,hi,he⟩ | he
    · exact ⟨0,i,by simpa using Nat.le_of_lt_succ hi,by simpa using he⟩
    omega

theorem ap_sum (p : Progression S q g a d) (hi : i ≤ n*q) :
    S.H (n*a+i*d) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.zero_mul] at hi
    simpa [show i=0 by omega] using S.zero
  | succ n ih =>
    rw [Nat.succ_mul] at hi
    let t := min i q
    have ht : t ≤ q := Nat.min_le_right _ _
    have hl : i-t ≤ n*q := by unfold t; omega
    have h := S.add (ih hl) (p.atoms t ht).1.1
    have e : i = i-t+t := by unfold t; omega
    rw [Nat.succ_mul,show i*d = (i-t)*d+t*d by rw [← Nat.add_mul,← e]]
    rw [show n*a+a+((i-t)*d+t*d)=n*a+(i-t)*d+(a+t*d) by omega]
    exact h

theorem too_many (p : Progression S q g a d) (hb : Atom S b)
    (off : ¬ InAP a d (q+1) b) (hn : 1 ≤ n) (he : b = n*a+i*d) : n*q < i := by
  by_cases h : n*q < i
  · exact h
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_mul] at he h
    by_cases hz : n = 0
    · subst n
      simp only [Nat.zero_mul] at he h
      exact False.elim (off ⟨i,by omega,by omega⟩)
    let t := min i q
    have ht : t ≤ q := Nat.min_le_right _ _
    have hi : i-t ≤ n*q := by unfold t; omega
    have hp := Nat.mul_pos (show 0 < n by omega) p.witness.positive
    have e : i = i-t+t := by unfold t; omega
    have e' : i*d = (i-t)*d+t*d := by rw [← Nat.add_mul,← e]
    exact False.elim (hb.2 _ _ ⟨ap_sum p hi,by omega⟩ (p.atoms t ht).1 (by omega))

/-- Reduction by any positive relation r*d = l*a, without first
having to normalize the residue class or establish coprimality. -/
theorem no_reduction (p : Progression S q g a d) (hb : Atom S b)
    (off : ¬ InAP a d (q+1) b) {r l : Nat} (hr : 0 < r) (rel : r*d = l*a)
    (hn : 1 ≤ n) (le : r ≤ n*q+1) (he : b = n*a+i*d) : False := by
  induction i using Nat.strongRecOn generalizing n with
  | ind i ih =>
    have h := too_many p hb off hn he
    have el : i = r+(i-r) := by omega
    have en := Nat.mul_le_mul_right q (show n ≤ n+l by omega)
    apply ih (i-r) (by omega) (n := n+l) (by omega) (by omega)
    rw [he,Nat.add_mul,← rel,Nat.add_assoc,← Nat.add_mul,← el]

theorem distinct_steps {c : Nat} (hd : B S d) (hc : B S c) (hne : c ≠ d)
    (he : c = d+x) : ¬ S.H x := by
  obtain ⟨f,hf,ef⟩ := hd
  obtain ⟨z,hz,ez⟩ := hc
  intro hx
  exact hf.1 (by rw [show f = z+x by omega]; exact hz.2 x ⟨hx,by omega⟩)

theorem step_coords (p : Progression S q g a d) (L : Layout S q a d b)
    (hx : B S x) (hp : 0 < x) (hne : x ≠ d) (lt : a+x < b) (hq : 2 ≤ q) :
    ∃ n i, 1 ≤ n ∧ n*q+2 ≤ i ∧ i ≤ (n+1)*q ∧ x = n*a+i*d := by
  have ha := p.witness.start.2 x (pad (.cons hx .nil) (by omega))
  obtain ⟨n,i,hi,he⟩ := below L ⟨ha,by omega⟩ lt
  rw [Nat.succ_mul] at he
  have ex : x = n*a+i*d := by omega
  have h1 : n*q < i := Nat.lt_of_not_ge (fun h =>
    step_gap S hx hp (by rw [ex]; exact ap_sum p h))
  have h2 : n*q+2 ≤ i := by
    by_cases h : i = n*q+1
    · rw [h,Nat.succ_mul] at ex
      exact False.elim (distinct_steps p.step hx hne (x := n*a+n*q*d)
        (by omega) (ap_sum p (Nat.le_refl _)))
    omega
  refine ⟨n,i,?_,h2,hi,ex⟩
  by_cases hn : n=0
  · subst n
    simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] at ex hi h2
    exact False.elim (p.excluded i (by omega) (by omega) (ex ▸ hx))
  omega

theorem impossible_pair (p : Progression S q g a d) (L : Layout S q a d b)
    (off : ¬ InAP a d (q+1) b) (hq : 2 ≤ q) {c e : Nat}
    (hx : M S x) (hc : B S c) (he : B S e)
    (pc : c > 0) (pe : e > 0) (nc : c ≠ d) (ne : e ≠ d)
    (eb : b = x+c+e) : False := by
  obtain ⟨u,w,_,ew⟩ := below L hx (by omega)
  have xa : a ≤ x := by rw [Nat.succ_mul] at ew; omega
  obtain ⟨n,i,hn,li,ui,ei⟩ := step_coords p L hc pc nc (by omega) hq
  obtain ⟨m,j,hm,lj,_,ej⟩ := step_coords p L he pe ne (by omega) hq
  let t := (n+1)*q+1-i
  have et : i+t = (n+1)*q+1 := by unfold t; omega
  have ht : t+1 ≤ q := by rw [Nat.succ_mul] at et; omega
  have ejq := Nat.mul_le_mul_right q hm
  rw [Nat.one_mul] at ejq
  have ed := Nat.mul_lt_mul_of_pos_right (show t < j by omega) p.pos
  have hh := p.witness.start.2 _ (pad (SumB.cons hc (repeatStep p.step t)) ht)
  obtain ⟨l,k,hk,ek⟩ := below L ⟨hh,by omega⟩ (by omega)
  let z := (n+1)*q+1
  have eq : (n+1)*a+z*d = (l+1)*a+k*d := by
    rw [show z=i+t by exact et.symm,Nat.add_mul i t,Nat.succ_mul n a]
    omega
  have ll : n+1 < l+1 := by
    by_cases h : l+1 ≤ n+1
    · have hq' := Nat.mul_le_mul_right q h
      have ha' := Nat.mul_le_mul_right a h
      have hd' := Nat.mul_lt_mul_of_pos_right (show k < z by unfold z; omega) p.pos
      omega
    omega
  have hl := Nat.mul_lt_mul_of_pos_right ll p.witness.positive
  have hzk : k < z := by
    by_cases h : z ≤ k
    · have := Nat.mul_le_mul_right d h
      omega
    omega
  have rel : (z-k)*d = (l-n)*a := by
    have h1 : z*d = k*d+(z-k)*d := by rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hzk)]
    have h2 : (l+1)*a = (n+1)*a+(l-n)*a := by
      rw [← Nat.add_mul,show n+1+(l-n)=l+1 by omega]
    omega
  have hb := (L b).mpr (.inr rfl)
  have hmul := Nat.mul_le_mul_right q (show n+1 ≤ u+1+n+m by omega)
  refine no_reduction p hb off (by omega) rel (n := u+1+n+m) (i := w+i+j)
    (by omega) (by unfold z; omega) ?_
  rw [Nat.add_mul _ m,Nat.add_mul _ n,Nat.add_mul _ j,Nat.add_mul w i]
  omega

theorem predecessor (idx : Index S q) (hq : 2 ≤ q)
    (p : Progression S q g a d) (L : Layout S q a d b)
    (off : ¬ InAP a d (q+1) b) (gap : ¬ S.H (b+d)) :
    ∃ y, S.H y ∧ b = y+d := by
  have ab := (L b).mpr (.inr rfl)
  obtain ⟨x,s,hx,hs,eb⟩ := idx.1 b ab.1
  have xp : 0 < x := by
    have h := hx.2 d (pad (.cons p.step .nil) (by omega))
    by_cases hz : x = 0
    · exact False.elim (step_gap S p.step p.pos (by rw [hz,Nat.zero_add] at h; exact h))
    omega
  cases q with
  | zero => omega
  | succ q =>
    cases q with
    | zero => omega
    | succ r =>
      cases hs with
      | @cons _ _ c hc hs =>
        cases hs with
        | @cons _ t e he ht =>
          have hy := hx.2 _ (pad ht (by omega))
          have h1 := hx.2 _ (pad (.cons he ht) (by omega))
          have h2 := hx.2 _ (pad (.cons hc ht) (by omega))
          by_cases nc : c = d
          · exact ⟨_,h1,by omega⟩
          by_cases ne : e = d
          · exact ⟨_,h2,by omega⟩
          have pc : 0 < c := by
            have h := hx.2 _ (.cons p.step (.cons he ht))
            by_cases h0 : c = 0
            · exact False.elim (gap (by rw [show b+d=x+(d+(e+t)) by omega]; exact h))
            omega
          have pe : 0 < e := by
            have h := hx.2 _ (.cons p.step (.cons hc ht))
            by_cases h0 : e = 0
            · exact False.elim (gap (by rw [show b+d=x+(d+(c+t)) by omega]; exact h))
            omega
          exact False.elim (impossible_pair p L off hq ⟨hy,by omega⟩ hc he pc pe nc ne (by omega))

/-- Lemma 2.2 without any predecessor hypothesis. -/
theorem dichotomy (idx : Index S q) (hq : 2 ≤ q)
    (p : Progression S q g a d) (L : Layout S q a d b)
    (off : ¬ InAP a d (q+1) b) :
    Nat.gcd a d = 1 ∧
      ((S.H (b+d) ∧ ∃ n, 1 ≤ n ∧ b+d=n*a) ∨
       (¬ S.H (b+d) ∧ ∃ n, 2 ≤ n ∧ b=n*a+(n*q+1)*d)) := by
  by_cases h : S.H (b+d)
  · have r := negative_branch p off L h
    exact ⟨r.2,.inl ⟨h,r.1⟩⟩
  have r := positive_with_predecessor p off L (predecessor idx hq p L off h)
  exact ⟨r.2,.inr ⟨h,r.1⟩⟩

end TraceIndex
