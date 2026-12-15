import Runs
namespace TraceIndex

variable {S : Semigroup} {q a b d n h P s : Nat}

theorem reverse_cut (r : Minus S q a d b n) (hq : 2 ≤ q)
    (hn : 2 ≤ n) (hs : 1 ≤ s) (ea : a=P+s+1) (ew : P=h*q+2)
    (row : h+1+d=(s+1)*n ∨ (s=1 ∧ h+2+d=(s+1)*n)) :
    Cut q a n d P s h ∧ Simple S d ∧
      ((h+1+d=(s+1)*n ∧ Two S d) ∨
       (s=1 ∧ h+2+d=(s+1)*n ∧ ∃ z, b=a+z ∧ Three S d z)) := by
  have cmp : h+1+d ≤ (s+1)*n := by omega
  have cut : Cut q a n d P s h := by
    refine ⟨ea,hs,by omega,by rw [Nat.succ_mul]; omega,cmp,?_⟩
    rintro ⟨l,hl,le⟩
    rw [show a-(P+1)=s by omega] at le
    have ll : h < l := by
      by_cases hle : l ≤ h
      · have := Nat.mul_le_mul_right q hle; omega
      omega
    rw [Nat.succ_mul] at cmp
    rcases row with h1|⟨_,h2⟩
    · rw [Nat.succ_mul] at h1; omega
    rw [Nat.succ_mul] at h2; omega
  have peak := c_peak r cut cut.low (Nat.le_refl _)
  have le := pf_le peak
  have bal : h+1+d < (s+1)*n → h*a+P*d+2*a = b+b := by
    intro lt
    have hh : h+2+d=(s+1)*n := by omega
    have es : s=1 := by omega
    have e := minus_balance r (i:=P) (by omega)
    rw [show a-P=s+1 by omega,← hh,es,Nat.two_mul,Nat.add_mul (h+2),Nat.add_mul h 2] at e
    omega
  have top : S.F=h*a+P*d := by
    rcases (minus_pf r cut hq).mp (frob (S := S)) with ⟨i,_,hi,ei⟩ | ⟨lt,ef⟩
    · have := Nat.mul_le_mul_right d hi; omega
    have es : s=1 := by omega
    rw [es,Nat.one_mul] at ef
    have := bal lt
    omega
  have dp := r.dPos
  have hd : B S d := by
    have hh := c_peak r cut (i := P-1) (by omega) (by omega)
    exact ⟨_,hh,by rw [Nat.add_assoc,← Nat.succ_mul,show (P-1).succ=P by omega,← top]⟩
  have aux : ∀ y, B S y → y=0 ∨ y=d ∨ (h+1+d < (s+1)*n ∧ s*b+y=S.F+a) := by
    rintro y ⟨f,hf,he⟩
    rcases (minus_pf r cut hq).mp hf with ⟨i,lo,hi,ei⟩ | ⟨lt,ee⟩
    · by_cases hip : i=P
      · subst i; exact .inl (by omega)
      have e : P*d=i*d+d := by rw [show P=i+1 by omega,Nat.succ_mul]
      exact .inr (.inl (by omega))
    exact .inr (.inr ⟨lt,by omega⟩)
  refine ⟨cut,?_⟩
  rcases row with tie|⟨es,eq⟩
  · have two : Two S d := by
      intro y
      constructor
      · intro hy
        rcases aux y hy with h|h|⟨hh,_⟩
        · exact .inl h
        · exact .inr h
        omega
      rintro (rfl|rfl)
      · exact zero_B S
      · exact hd
    exact ⟨binary_simple two dp,.inl ⟨tie,two⟩⟩
  have lt : h+1+d < (s+1)*n := by omega
  have := bal lt
  have hz : PF S (b-a) := (minus_pf r cut hq).mpr
    (.inr ⟨lt,by rw [es,Nat.one_mul]; omega⟩)
  have three : Three S d (b-a) := by
    intro y
    constructor
    · intro hy
      rcases aux y hy with hh|hh|⟨_,e⟩
      · exact .inl hh
      · exact .inr (.inl hh)
      rw [es,Nat.one_mul] at e
      exact .inr (.inr (by omega))
    rintro (rfl|rfl|hh)
    · exact zero_B S
    · exact hd
    exact ⟨_,hz,by omega⟩
  exact ⟨three_simple three dp (.inl (pf_preserves hz)),.inr ⟨es,eq,b-a,by omega,three⟩⟩

theorem reverse_AB (r : Minus S q a d b n) (hq : 2 ≤ q)
    (hn : 2 ≤ n) (hs : 1 ≤ s) (hh : 1 ≤ h) (ea : a=h*q+s+3)
    (row : h+1+d=(s+1)*n ∨ (s=1 ∧ h+2+d=(s+1)*n)) :
    Index S q ∧ Simple S d ∧ Table S q a d b := by
  obtain ⟨c,sm,hc⟩ := reverse_cut r hq hn hs (P := h*q+2) (by omega) rfl row
  have hhq := Nat.mul_le_mul_right q hh
  rw [Nat.one_mul] at hhq
  have gap : ¬ S.H (a+(q+1)*d) := by
    have mul := Nat.mul_le_mul_right n (show s+1 ≤ a-(q+1) by omega)
    have := c.cmp
    rw [← Nat.one_mul a,minus_membership r (by omega : q+1<a),Nat.one_mul]
    omega
  have big : a < b+d := by
    have := Nat.mul_le_mul_right a hn
    rw [Nat.two_mul] at this
    rw [r.eq]; omega
  have start : Run S d q b := by
    intro i hi
    have hb := r.bMem.2
    cases i with
    | zero => simpa using r.bMem
    | succ i =>
      have hh' := Nat.mul_le_mul_right q r.pos
      rw [Nat.one_mul] at hh'
      refine ⟨?_,by omega⟩
      rw [Nat.succ_mul,show b+(i*d+d)=n*a+i*d by have := r.eq; omega]
      exact pure_C r.layout (by omega)
  refine ⟨index_from_runs hq r.layout sm gap (fun _ => no_left r.layout r.dPos big)
    ⟨b,0,start,by omega,by simp⟩,sm,?_⟩
  rcases hc with ⟨e,ht⟩|⟨es,e,z,ez,ht⟩
  · exact .A hn (h := h+1) (by omega) hs r.eq (by rw [Nat.mul_comm]; exact e)
      (by simpa using ea) ht
  rw [es,Nat.two_mul] at e
  exact .B' hn (h := h+1) (by omega) r.eq (by omega) (by simp; omega) ez ht

end TraceIndex
