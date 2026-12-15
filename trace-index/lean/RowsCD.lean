import RowsAB
namespace TraceIndex
variable {S : Semigroup} {q a b d p g i j l m x u L : Nat}

theorem plus_size (r : Plus S q a d b p) (w : Progression S q g a d)
    (off : ¬ InAP a d (q+1) b) : p*q+1 < a := by
  have hp := r.pos
  have dp := r.dPos
  by_cases h : a ≤ p*q+1
  · have hi := Nat.mul_le_mul_right q (Nat.le_add_right p d)
    have e : b=(p+d)*a+(p*q+1-a)*d := by
      rw [Nat.add_mul,Nat.mul_comm d a,Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le h]
      exact r.eq
    have pa := r.aPos
    have := too_many w ((r.layout _).mpr (.inr rfl)) off (by omega) e
    omega
  omega

theorem cap_range (hp : 0 < p) :
    cap q p l + q ≤ cap q p (l+1) ∧ cap q p (l+1) ≤ cap q p l + q + 1 := by
  have lo := cap_mono (q := 0) hp (show l ≤ l+1 by omega)
  have hi := cap_mono (q := 0) hp (show l+1 ≤ l+p by omega)
  simp only [cap,Nat.mul_zero,Nat.zero_add,Nat.add_div_right l hp] at lo hi
  unfold cap
  rw [Nat.succ_mul]
  omega

theorem top_level (r : Plus S q a d b p) (hq : 2 ≤ q)
    (size : p*q+1 < a) :
    ∃ m, cap q p m < a-1 ∧ a-1 ≤ cap q p (m+1) ∧
      S.F=m*a+(a-1)*d := by
  have hp := r.pos
  have hp' : 0 < p := by omega
  have ini : a-1 ≤ cap q p a := by
    have mul := Nat.mul_le_mul_left a (show 1 ≤ q by omega)
    rw [Nat.mul_one] at mul
    exact Nat.le_trans (by omega : a-1 ≤ a*q) (Nat.le_add_right _ _)
  obtain ⟨k,hk,hn⟩ := least (P := fun k => a-1 ≤ cap q p k) ini
  cases k with
  | zero => simp [cap] at hk; omega
  | succ m =>
    have low : cap q p m < a-1 := Nat.lt_of_not_ge (fun h => by have := hn _ h; omega)
    have pe : Peak q a p m (a-1) := ⟨by omega,low,hk,by omega,by omega⟩
    have le := pf_le ((plus_pf r).mpr ⟨_,_,pe,rfl⟩)
    obtain ⟨l,i,⟨ia,lo,_,_,_⟩,he⟩ := (plus_pf r).mp (frob (S := S))
    have lm : l ≤ m := Nat.le_of_not_gt (fun h => by have := cap_mono (q := q) hp' (show m+1 ≤ l from h); omega)
    have hl := Nat.mul_le_mul_right a lm
    have hi := Nat.mul_le_mul_right d (show i ≤ a-1 by omega)
    exact ⟨m,low,hk,by omega⟩

theorem plus_width (r : Plus S q a d b p) (hq : 2 ≤ q)
    (w : Progression S q g a d) (size : p*q+1 < a)
    (lo : cap q p m < a-1) (hi : a-1 ≤ cap q p (m+1))
    (top : S.F=m*a+(a-1)*d) : a=cap q p m+3 := by
  have hp := r.pos
  have dp := r.dPos
  have hp' : 0 < p := by omega
  have pq := Nat.mul_le_mul_right q hp
  rw [Nat.two_mul] at pq
  obtain ⟨f,hf,ef⟩ := w.step
  obtain ⟨l,i,⟨ia,il,iu,_,_⟩,ei⟩ := (plus_pf r).mp hf
  have lm : l ≤ m := Nat.le_of_not_gt (fun h => by have := cap_mono (q := q) hp' (show m+1 ≤ l from h); omega)
  have ilt : i < a-1 := by
    by_cases hh : l<m
    · have := cap_mono (q := q) hp' (show l+1 ≤ m from hh); omega
    have e : (i+1)*d=(a-1)*d := by rw [show l=m by omega] at ei; rw [Nat.succ_mul]; omega
    have := Nat.eq_of_mul_eq_mul_right dp e
    omega
  have mul := Nat.mul_le_mul_right a lm
  have e : (i+1)*d=(a-1)*d := by
    have le := Nat.mul_le_mul_right d ilt
    rw [Nat.succ_mul] at le ⊢
    omega
  have eq := Nat.eq_of_mul_eq_mul_right dp e
  have em : l*a=m*a := by rw [Nat.succ_mul] at e; omega
  have := Nat.eq_of_mul_eq_mul_right r.aPos em
  subst l
  by_cases lt : cap q p m < a-3
  · have pe : Peak q a p m (a-3) := ⟨by omega,lt,by omega,by omega,by omega⟩
    have hf' := (plus_pf r).mpr ⟨_,_,pe,rfl⟩
    exact False.elim (w.excluded 2 (by omega) (by omega) ⟨_,hf',by
      rw [Nat.add_assoc,← Nat.add_mul,show a-3+2=a-1 by omega]; exact top.symm⟩)
  omega


theorem div_unique (hp : 0 < p) (lo : L*p ≤ m) (hi : m < (L+1)*p) : m/p=L :=
  Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hi))
    ((Nat.le_div_iff_mul_le hp).mpr lo)

theorem early (hp : 2 ≤ p) (size : a=cap q p m+3)
    (pe : Peak q a p l i) (lt : l<m) :
    l+1=(m/p)*p ∧ i=cap q p l+1 ∧ m-l<p ∧
      a-1=i+((m-l)*q+2) := by
  obtain ⟨_,lo,_,near,flat⟩ := pe
  have hp' : 0 < p := by omega
  have hl := cap_mono (q := q) hp' (show l+1 ≤ m from lt)
  have range := (cap_range (q := q) (l := l) hp').2
  have fi : i=cap q p l+1 := by omega
  have fcap : cap q p (l+1)=cap q p l+q+1 := by omega
  have jump : (l+1)/p=l/p+1 := by
    unfold cap at fcap
    rw [Nat.succ_mul] at fcap; omega
  have eq : (l/p+1)*p=l+1 := by
    have le : (l/p+1)*p ≤ l+1 := (Nat.le_div_iff_mul_le hp').mp (by omega)
    have gt : l < (l/p+1)*p := (Nat.div_lt_iff_lt_mul hp').mp (by omega)
    omega
  have close : m < l+p := by
    by_cases h : l+p ≤ m
    · have h' := cap_mono (q := q) hp' h
      rw [cap_period hp'] at h'; omega
    omega
  have em := div_unique (m := m) (L := l/p+1) hp' (by omega)
    (by rw [Nat.succ_mul (l/p+1)]; omega)
  have dist : a-1=i+((m-l)*q+2) := by
    have hm := Nat.mul_le_mul_right q (Nat.le_of_lt lt)
    unfold cap at fi size
    rw [sub_times]
    omega
  exact ⟨by rw [em,eq],fi,by omega,dist⟩

theorem special_peak (hp : 2 ≤ p) (hq : 2 ≤ q) (size : a=cap q p m+3)
    (el : l+1=L*p) (em : m=l+u) (hu : 1 ≤ u) (lt : u<p) :
    Peak q a p l (cap q p l+1) ∧ a-1=cap q p l+1+(u*q+2) := by
  have hp' : 0 < p := by omega
  have lp : 1 ≤ L := by
    by_cases hz : L=0
    · rw [hz,Nat.zero_mul] at el; omega
    omega
  have divl := div_unique (m := l) (L := L-1) hp'
    (by rw [sub_times,Nat.one_mul]; omega)
    (by rw [Nat.sub_add_cancel lp]; omega)
  have divm := div_unique (m := m) (L := L) hp' (by omega) (by rw [Nat.succ_mul]; omega)
  have div1 : (l+1)/p=L := by rw [el,Nat.mul_div_cancel _ hp']
  have step : cap q p (l+1)=cap q p l+1+q := by
    unfold cap
    rw [Nat.succ_mul]; omega
  have et : a=cap q p l+1+(u*q+2)+1 := by
    unfold cap at size ⊢
    have ee : m*q=l*q+u*q := by rw [em,Nat.add_mul]
    omega
  have hmul := Nat.mul_le_mul_right q (show u+1 ≤ p from lt)
  rw [Nat.succ_mul] at hmul
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,by omega⟩

def extra (u q a d : Nat) := u*a+(u*q+2)*d

theorem plus_offsets (r : Plus S q a d b p) (hq : 2 ≤ q)
    (hd : B S d) (size : a=cap q p m+3)
    (top : S.F=m*a+(a-1)*d) (el : l+1=L*p)
    (em : m=l+u) (hu : 1 ≤ u) (le : u ≤ p) :
    (u=p ∧ Two S d) ∨ (u<p ∧ Three S d (extra u q a d)) := by
  have hp := r.pos
  have hp' : 0 < p := by omega
  have divm := div_unique (m := m) (L := L) hp' (by omega)
    (by rw [Nat.succ_mul]; omega)
  have aux : ∀ y, B S y → y=0 ∨ y=d ∨ (u<p ∧ y=extra u q a d) := by
    rintro y ⟨f,hf,ef⟩
    obtain ⟨j,i,pe,ei⟩ := (plus_pf r).mp hf
    have lm : j ≤ m := by
      by_cases lt : m+1 ≤ j
      · have hm := cap_mono (q := q) hp' lt
        have rg := (cap_range (q := q) (l := m) hp').1
        have := pe.1
        have := pe.2.1
        omega
      omega
    by_cases eq : j=m
    · subst j
      have hi := pe.1
      have lo := pe.2.1
      by_cases e : i=a-1
      · subst i; exact .inl (by omega)
      have ed : (a-1)*d=i*d+d := by rw [show a-1=i+1 by omega,Nat.succ_mul]
      exact .inr (.inl (by omega))
    obtain ⟨ej,_,lt,dist⟩ := early hp size pe (by omega)
    rw [divm,← el] at ej
    have je : j=l := by omega
    subst j
    rw [show m-l=u by omega] at dist
    rw [em,Nat.add_mul,dist,Nat.add_mul i] at top
    rw [em] at lt
    exact .inr (.inr ⟨by omega,by unfold extra; omega⟩)
  by_cases eq : u=p
  · refine .inl ⟨eq,?_⟩
    intro y
    constructor
    · intro h
      rcases aux y h with e|e|⟨lt,_⟩
      · exact .inl e
      · exact .inr e
      omega
    rintro (rfl|rfl)
    · exact zero_B S
    exact hd
  have lt : u < p := by omega
  obtain ⟨pe,dist⟩ := special_peak hp hq size el em hu lt
  have hf := (plus_pf r).mpr ⟨_,_,pe,rfl⟩
  refine .inr ⟨lt,?_⟩
  intro y
  constructor
  · intro h
    rcases aux y h with e|e|⟨_,e⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  rintro (rfl|rfl|rfl)
  · exact zero_B S
  · exact hd
  · refine ⟨_,hf,?_⟩
    rw [top,em,Nat.add_mul l,dist,Nat.add_mul (cap q p l+1)]
    unfold extra
    omega


theorem test_extra (r : Plus S q a d b p) (hq : 2 ≤ q)
    (w : Progression S q g a d) (big : p*q+1 < a) (lt : u<p)
    (hz : B S (extra u q a d)) :
    u+1=p ∧ a ≤ 2*(p*q+1)-q := by
  have hp := r.pos
  have hp' : 0<p := by omega
  have up : u+1=p := by
    by_cases h : u+1 < p
    · have hs := join (SumB.cons hz .nil) (repeatStep w.step (q-1))
      have hh := w.witness.start.2 _ (pad hs (by omega))
      rw [Nat.add_zero] at hh
      have e : a+(extra u q a d+(q-1)*d)=(u+1)*a+((u+1)*q+1)*d := by
        unfold extra
        rw [Nat.succ_mul u a,Nat.succ_mul u q,Nat.add_assoc,← Nat.add_mul (u*q+2) (q-1),
          show u*q+2+(q-1)=u*q+q+1 by omega]; omega
      have hm := Nat.mul_le_mul_right q (Nat.le_of_lt h)
      rw [e,plus_membership r (by omega),cap,Nat.div_eq_of_lt h] at hh
      omega
    omega
  refine ⟨up,?_⟩
  by_cases h : 2*(p*q+1)-q<a
  · have hs := join (repeatStep hz 2) (repeatStep w.step (q-2))
    have hh := w.witness.start.2 _ (pad hs (by omega))
    have eq : p*q=u*q+q := by rw [← up,Nat.succ_mul]
    have hdiv := div_unique hp' (m := 2*u+1) (L := 1)
      (by rw [Nat.one_mul]; omega) (by rw [Nat.two_mul]; omega)
    have e : a+(2*extra u q a d+(q-2)*d)=(2*u+1)*a+(2*(p*q+1)-q)*d := by
      unfold extra
      rw [Nat.mul_add,← Nat.mul_assoc 2 u,← Nat.mul_assoc 2 (u*q+2),
        Nat.add_assoc,← Nat.add_mul (2*(u*q+2)),Nat.succ_mul (2*u),
        show 2*(u*q+2)+(q-2)=2*(p*q+1)-q by omega]
      omega
    rw [e,plus_membership r h,cap,hdiv,Nat.succ_mul (2*u),Nat.mul_assoc] at hh
    omega
  omega

theorem rows_CD (r : Plus S q a d b p) (hq : 2 ≤ q)
    (w : Progression S q g a d) (off : ¬ InAP a d (q+1) b) :
    (a=2*((p-1)*q+2) ∧ Three S d (extra (p-1) q a d)) ∨
    (∃ L, 1 ≤ L ∧ a=L*(p*q+1)+(p-1)*q+3 ∧ Two S d) := by
  have big := plus_size r w off
  obtain ⟨m,lo,hi,top⟩ := top_level r hq big
  have size := plus_width r hq w big lo hi top
  have hp := r.pos
  have hp' : 0<p := by omega
  let L := m/p
  have ml : L*p ≤ m := (Nat.le_div_iff_mul_le hp').mp (Nat.le_refl _)
  have lm : m < (L+1)*p := (Nat.div_lt_iff_lt_mul hp').mp (Nat.lt_succ_self _)
  have pos : 1 ≤ L := by
    by_cases h : L=0
    · have hmp : m+1 ≤ p := by rw [h,Nat.one_mul] at lm; omega
      have hm := Nat.mul_le_mul_right q hmp
      rw [Nat.succ_mul] at hm
      change a=m*q+L+3 at size
      omega
    exact Nat.pos_of_ne_zero h
  have hpos := Nat.mul_pos pos hp'
  let l := L*p-1
  let u := m-l
  have el : l+1=L*p := by unfold l; omega
  have em : m=l+u := by unfold u; omega
  have hu : 1 ≤ u := by unfold u; omega
  have le : u ≤ p := by rw [Nat.succ_mul] at lm; omega
  have ea : a=L*(p*q+1)+(u-1)*q+3 := by
    have e : m=L*p+(u-1) := by omega
    change a=m*q+L+3 at size
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,
      Nat.add_right_comm _ L,← Nat.add_mul,← e]
    omega
  rcases plus_offsets r hq w.step size top el em hu le with ⟨eq,ht⟩ | ⟨lt,ht⟩
  · exact .inr ⟨L,pos,by rw [eq] at ea; exact ea,ht⟩
  obtain ⟨up,bound⟩ := test_extra r hq w big lt ((ht _).mpr (.inr (.inr rfl)))
  have eL : L=1 := by
    by_cases h : 2 ≤ L
    · have := Nat.mul_le_mul_right (p*q+1) h; omega
    omega
  rw [eL,Nat.one_mul] at ea
  have eq1 : p*q=u*q+q := by rw [← up,Nat.succ_mul]
  have eq2 : (u-1)*q+q=u*q := by rw [← Nat.succ_mul,show (u-1).succ=u by omega]
  rw [show p-1=u by omega]
  exact .inl ⟨by omega,ht⟩

end TraceIndex
