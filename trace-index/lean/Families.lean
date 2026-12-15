import Generation
namespace TraceIndex
variable {S : Semigroup} {q a b d n h p s L x g : Nat}

/-- Exactly the arithmetic restrictions in Table 1. No assumption on B,
the embedding dimension, trace, minimality or Apéry elements. -/
inductive Parameters (q a d b : Nat) : Prop
  | A {n h s} : 2 ≤ n → 2 ≤ h → 1 ≤ s → b+d=n*a →
      h+d=n*(s+1) → a=(h-1)*q+s+3 → Parameters q a d b
  | B {n h} : 2 ≤ n → 2 ≤ h → b+d=n*a → h+d+1=2*n →
      a=(h-1)*q+4 → Parameters q a d b
  | C {p} : 2 ≤ p → b=p*a+(p*q+1)*d → a=2*((p-1)*q+2) → Parameters q a d b
  | D {p L} : 2 ≤ p → 1 ≤ L → b=p*a+(p*q+1)*d →
      a=L*(p*q+1)+(p-1)*q+3 → Parameters q a d b

structure Family (S : Semigroup) (q a d b : Nat) : Prop where
  positive : 0<d
  coprime : Nat.gcd a d=1
  parameters : Parameters q a d b
  generated : Generated S q a d b

structure Verified (S : Semigroup) (q a d b : Nat) : Prop where
  layout : Layout S q a d b
  outside : ¬ InAP a d (q+1) b
  index : Index S q
  simple : Simple S d
  table : Table S q a d b

theorem data_family (D : Data S q g a d b) : Family S q a d b := by
  refine ⟨D.progression.pos,D.co,?_,layout_generates D.layout⟩
  cases D.table with
  | A hn hh hs eb he ea _ => exact .A hn hh hs eb he ea
  | B' hn hh eb he ea _ _ => exact .B hn hh eb he ea
  | C hp eb ea _ => exact .C hp eb ea
  | D hp hl eb ea _ => exact .D hp hl eb ea

theorem verify_minus (hq : 2 ≤ q) (dp : 0 < d) (co : Nat.gcd a d=1)
    (gen : Generated S q a d b) (hn : 2 ≤ n) (hs : 1 ≤ s) (hh : 1 ≤ h)
    (ea : a=h*q+s+3) (eb : b+d=n*a)
    (row : h+1+d=(s+1)*n ∨ (s=1 ∧ h+2+d=(s+1)*n)) :
    Verified S q a d b := by
  obtain ⟨lay,off⟩ := minus_minimal gen co hn hs hh ea eb row
  have r : Minus S q a d b n := ⟨by omega,co,eb,lay,by omega,dp⟩
  obtain ⟨idx,sm,ht⟩ := reverse_AB r hq hn hs hh ea row
  exact ⟨lay,off,idx,sm,ht⟩

theorem sufficiency (hq : 2 ≤ q) (f : Family S q a d b) :
    Verified S q a d b := by
  obtain ⟨dp,co,pr,gen⟩ := f
  cases pr with
  | @A n h s hn hh hs eb he ea =>
    rw [Nat.mul_comm] at he
    exact verify_minus hq dp co gen hn hs (h := h-1) (by omega) ea eb (.inl (by omega))
  | @B n h hn hh eb he ea =>
    exact verify_minus hq dp co gen hn (s := 1) (by omega) (h := h-1) (by omega)
      (by omega) eb (.inr ⟨rfl,by omega⟩)
  | @C p hp eb ea =>
    have eq : (p-1)*q+q=p*q := by rw [← Nat.succ_mul,show (p-1).succ=p by omega]
    have pq := Nat.mul_le_mul_right q hp
    rw [Nat.two_mul] at pq
    obtain ⟨lay,off⟩ := plus_minimal gen co hp hq (by omega) eb
    have r : Plus S q a d b p := ⟨hp,co,eb,lay,by omega,dp⟩
    obtain ⟨idx,sm,ht⟩ := reverse_C r hq ea
    exact ⟨lay,off,idx,sm,ht⟩
  | @D p L hp hl eb ea =>
    have pq := Nat.mul_le_mul_right (p*q+1) hl
    rw [Nat.one_mul] at pq
    obtain ⟨lay,off⟩ := plus_minimal gen co hp hq (by omega) eb
    have r : Plus S q a d b p := ⟨hp,co,eb,lay,by omega,dp⟩
    obtain ⟨idx,sm,ht⟩ := reverse_D r hq hl ea
    exact ⟨lay,off,idx,sm,ht⟩

theorem layout_count (lay : Layout S q a d b) (dp : 0<d)
    (off : ¬ InAP a d (q+1) b) : Count (Atom S) (q+2) := by
  let A := (lineList d q).map (fun i => a+i)
  have nd : A.Nodup := by
    suffices ∀ l : List Nat, l.Nodup → (l.map (fun i => a+i)).Nodup from
      this _ (nodup_line dp)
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
      exact hn ((Nat.add_left_cancel he) ▸ hk)
  have mem : ∀ x, x ∈ A ↔ InAP a d (q+1) x := by
    intro y
    unfold A
    rw [List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj,rfl⟩ := in_list.mp hi
      exact ⟨j,by omega,rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨_,in_list.mpr ⟨j,by omega,rfl⟩,rfl⟩
  refine ⟨b::A,List.nodup_cons.mpr ⟨fun h => off ((mem _).mp h),nd⟩,
    by simp [A,lineList],?_⟩
  intro y
  rw [List.mem_cons,mem,lay y,or_comm]

/-- Theorem 1.2, the iff for any given numerical semigroup. -/
theorem four_families (S : Semigroup) (hq : 2 ≤ q) :
    (Count (Atom S) (q+2) ∧ Index S q) ↔ ∃ a d b, Family S q a d b := by
  constructor
  · rintro ⟨⟨A,hn,hv,he⟩,idx⟩
    obtain ⟨g,a,d,b,D⟩ := necessity idx hq (G := A) ⟨hn,he⟩ hv
    exact ⟨a,d,b,data_family D⟩
  rintro ⟨a,d,b,f⟩
  have v := sufficiency hq f
  exact ⟨layout_count v.layout f.positive v.outside,v.index⟩
end TraceIndex
