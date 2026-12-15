import Windows
namespace TraceIndex
variable {S : Semigroup} {q a b d n i j k x y z h t u l w P s : Nat}

def back (n s l : Nat) := min s (l/n)
def startAt (a d n s l : Nat) := l*a-back n s l*d
def widthAt (q n s l : Nat) := back n s l+l*q

theorem backward (r : Minus S q a d b n) (hl : 0<l)
    (hu : u*n ≤ l) : ∃ x, M S x ∧ x+u*d=l*a := by
  have eq : u*b+u*d=u*n*a := by rw [← Nat.mul_add,r.eq,Nat.mul_assoc]
  have ee : (l-u*n)*a+u*n*a=l*a := by rw [← Nat.add_mul,Nat.sub_add_cancel hu]
  refine ⟨_,⟨S.add (multiples r.aMem.1 (l-u*n)) (multiples r.bMem.1 u),?_⟩,by omega⟩
  by_cases hz : u=0
  · subst u; simpa using Nat.mul_pos hl r.aPos
  have := Nat.mul_pos (show 0<u by omega) r.bMem.2; omega

theorem base_shift (r : Minus S q a d b n) (hl : 0<l) (s : Nat) :
    startAt a d n s l+back n s l*d=l*a := by
  have hu := (Nat.le_div_iff_mul_le r.pos).mp (Nat.min_le_right s (l/n))
  obtain ⟨x,_,he⟩ := backward r hl hu
  unfold startAt back; omega

theorem minus_run (r : Minus S q a d b n) (hl : 0<l) (s : Nat) :
    Run S d (widthAt q n s l) (startAt a d n s l) := by
  intro i hi
  have e := base_shift r hl s
  unfold widthAt at hi
  by_cases le : back n s l ≤ i
  · have eq : i*d=back n s l*d+(i-back n s l)*d := by
      rw [← Nat.add_mul,Nat.add_sub_of_le le]
    have pos := Nat.mul_pos hl r.aPos
    rw [show startAt a d n s l+i*d=l*a+(i-back n s l)*d by omega]
    exact ⟨pure_C r.layout (by omega),by omega⟩
  have hu := (Nat.le_div_iff_mul_le r.pos).mp
    (show back n s l-i ≤ l/n from Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_right _ _))
  obtain ⟨x,hx,ex⟩ := backward r hl hu
  have eq : (back n s l-i)*d+i*d=back n s l*d := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : i ≤ back n s l)]
  rwa [show startAt a d n s l+i*d=x by omega]

theorem minus_block (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (hl : 0<l) (small : l ≤ h) :
    Block S d (widthAt q n s l) (startAt a d n s l) := by
  have size := c.size
  have low := c.low
  have cmp := c.cmp
  have he := base_shift r hl s
  have hd := r.dPos
  refine ⟨minus_run r hl s,?_,?_⟩
  · intro x hx ex
    let u := back n s l+1
    have eq : x+u*d=l*a := by unfold u; rw [Nat.succ_mul]; omega
    by_cases le : u ≤ s
    · have hgt : l<u*n := by
        by_cases hn : u*n≤l
        · have ht := (Nat.le_div_iff_mul_le r.pos).mpr hn
          unfold u back at *; omega
        omega
      have a1 := b_side r c (show 1≤u by unfold u; omega) le
      have bal : u*b+u*d=u*n*a := by rw [← Nat.mul_add,r.eq,Nat.mul_assoc]
      have add : u*n*a=l*a+(u*n-l-1)*a+a := by
        rw [← Nat.add_mul,← Nat.succ_mul,show (l+(u*n-l-1)).succ=u*n by omega]
      exact a1.2 ⟨_,S.add hx.1 (multiples r.aMem.1 (u*n-l-1)),by omega⟩
    have eu : u=s+1 := by unfold u back at *; omega
    have ap := ap_left r c c.low c.high (Nat.le_refl _)
    have sum : u*d+P*d=d*a := by rw [← Nat.add_mul,show u+P=a by omega,Nat.mul_comm]
    have add : (h+1)*a+d*a=l*a+(h+d-l)*a+a := by
      rw [← Nat.add_mul,← Nat.add_mul l,← Nat.succ_mul,show (l+(h+d-l)).succ=h+1+d by omega]
    exact ap.2 ⟨_,S.add hx.1 (multiples r.aMem.1 (h+d-l)),by omega⟩
  intro hx
  have le := Nat.mul_le_mul_right q small
  have cmp' := Nat.mul_le_mul_right n (show s+1 ≤ a-(l*q+1) by omega)
  have eq : startAt a d n s l+(widthAt q n s l+1)*d=l*a+(l*q+1)*d := by
    unfold widthAt
    rw [Nat.add_assoc (back n s l),Nat.add_mul (back n s l)]
    omega
  have hm := hx.1
  rw [eq,minus_membership r (by omega)] at hm
  omega

theorem minus_forward (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (hl : h+1 ≤ l) : Forever S d (l*a) := by
  have ea := c.size
  have cmp : s*n ≤ h+1+d := by
    by_cases ht : h+1+d ≤ s*n
    · have hi : P+1 ≤ (h+2)*q := by
        have := c.high
        have low := c.low
        have pos : 0<q := by by_cases h0 : q=0; simp [h0] at this low; omega; omega
        rw [Nat.succ_mul (h+1)]; omega
      by_cases hlt : h+1+d<s*n
      · exact False.elim (c.next ⟨h+2,hi,by rw [show a-(P+1)=s by omega]; omega⟩)
      omega
    omega
  have le := Nat.mul_le_mul_right q hl
  have hi := c.high
  have pos := Nat.mul_pos (by omega : 0<l) r.aPos
  intro i
  refine ⟨?_,by omega⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lt : i<a
    · rw [minus_membership r lt]
      by_cases small : i ≤ l*q
      · exact .inl small
      have := Nat.mul_le_mul_right n (by omega : a-i ≤ s)
      exact .inr (by omega)
    have hh := S.add (ih (i-a) (by have := r.aPos; omega)) (multiples r.aMem.1 d)
    rw [Nat.mul_comm d a,Nat.add_assoc,← Nat.add_mul,
      Nat.sub_add_cancel (by omega : a ≤ i)] at hh
    exact hh

theorem forever_add (f : Forever S d x) (hy : S.H y) : Forever S d (x+y) := by
  intro i
  have h := f i
  rw [show x+y+i*d=x+i*d+y by omega]
  have := h.2
  exact ⟨S.add h.1 hy,by omega⟩

theorem long_back (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (ht : s+1 ≤ t) : Forever S d (t*b) := by
  have cmp := c.cmp
  have bal := minus_balance r (i:=P) (by have := c.size; omega)
  rw [show a-P=s+1 by have := c.size; omega] at bal
  let m := (s+1)*n-d
  have eq : (s+1)*b=m*a+P*d := by
    have em : m*a+d*a=(s+1)*n*a := by
      rw [← Nat.add_mul,show m+d=(s+1)*n by unfold m; omega]
    omega
  have f := minus_forward r c (l:=m) (by unfold m; omega)
  have y : Forever S d ((s+1)*b) := by
    intro i
    rw [eq,Nat.add_assoc,← Nat.add_mul]
    exact f _
  have ff := forever_add y (multiples r.bMem.1 (t-(s+1)))
  rwa [← Nat.add_mul,Nat.add_sub_of_le ht] at ff

/-- Theorem 4.2(i). The signed lower endpoint is encoded by startAt. -/
theorem minus_trace (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (sm : Simple S d) (pos : 1 ≤ j) :
    (M S x ∧ ¬ T S j x) ↔
      ∃ l i, 0 < l ∧ l ≤ h ∧ widthAt q n s l < j ∧
        i ≤ widthAt q n s l ∧ x=startAt a d n s l+i*d := by
  constructor
  · rintro ⟨hx,hn⟩
    have px := hx.2
    have finish : ∀ l i, 0<l → i ≤ widthAt q n s l → x=startAt a d n s l+i*d →
        l ≤ h → widthAt q n s l < j := by
      intro l i hl hi he le
      have H := (block_iff sm pos (minus_block r c hl le) hi).mpr
      rw [he] at hn
      exact Nat.lt_of_not_ge (fun h => hn (H h))
    rcases minus_coords r hx.1 with ⟨l,i,hi,ee⟩ | ⟨m,t,ee⟩
    · have hl : 0<l := by
        by_cases hz : l=0
        · subst l; simp at hi; rw [hi] at ee; simp at ee; omega
        omega
      by_cases le : l ≤ h
      · have hi' : back n s l+i ≤ widthAt q n s l := by unfold widthAt; omega
        have he : x=startAt a d n s l+(back n s l+i)*d := by
          have := base_shift r hl s
          rw [Nat.add_mul]; omega
        exact ⟨_,_,hl,le,finish _ _ hl hi' he le,hi',he⟩
      have hf : Forever S d x := by
        intro k
        rw [ee,Nat.add_assoc,← Nat.add_mul]
        exact minus_forward r c (by omega : h+1≤l) _
      exact False.elim (hn (forever_trace sm pos hf))
    by_cases ht : s<t
    · have hf := forever_add (long_back r c ht) (multiples r.aMem.1 m)
      rw [Nat.add_comm,← ee] at hf
      exact False.elim (hn (forever_trace sm pos hf))
    let l := m+t*n
    have eq : x+t*d=l*a := by
      unfold l
      rw [ee,Nat.add_assoc,← Nat.mul_add,r.eq,Nat.add_mul,Nat.mul_assoc]
    have hl : 0<l := by
      by_cases hz : l=0
      · rw [hz,Nat.zero_mul] at eq; omega
      omega
    have lt : t ≤ back n s l := by
      have e := (Nat.le_div_iff_mul_le r.pos).mpr (by unfold l; omega : t*n ≤ l)
      unfold back; omega
    have hi : back n s l-t ≤ widthAt q n s l := by unfold widthAt; omega
    have he : x=startAt a d n s l+(back n s l-t)*d := by
      have := base_shift r hl s
      have e : (back n s l-t)*d+t*d=back n s l*d := by
        rw [← Nat.add_mul,Nat.sub_add_cancel lt]
      omega
    by_cases le : l ≤ h
    · exact ⟨_,_,hl,le,finish _ _ hl hi he le,hi,he⟩
    have hf : Forever S d x := by
      intro k
      by_cases low : k≤t
      · rw [he,Nat.add_assoc,← Nat.add_mul]
        exact minus_run r hl s _ (by unfold widthAt; omega)
      have e : t*d+(k-t)*d=k*d := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
      rw [← e,← Nat.add_assoc,eq]
      exact minus_forward r c (by omega : h+1≤l) _
    exact False.elim (hn (forever_trace sm pos hf))
  rintro ⟨l,i,hl,h,lt,hi,rfl⟩
  have W := minus_block r c hl h
  exact ⟨W.run i hi,fun hh => Nat.not_le_of_gt lt ((block_iff sm pos W hi).mp hh)⟩

end TraceIndex
