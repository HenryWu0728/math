import Peaks
namespace TraceIndex
variable {S : Semigroup} {q a b d n l m k i j t x y g P s h : Nat}

theorem frob : PF S S.F := by
  exact ⟨S.gap, fun x hx => S.conductor _ (by have := hx.2; omega)⟩

theorem pf_le (hf : PF S x) : x ≤ S.F :=
  Nat.le_of_not_gt (fun lt => hf.1 (S.conductor _ lt))

theorem minus_top (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (hq : 2 ≤ q) (p : Progression S q g a d) : S.F=h*a+P*d := by
  have dp := r.dPos
  have high := c.high
  have low := c.low
  have peak := c_peak r c c.low (Nat.le_refl _)
  have le := pf_le peak
  have top_le : ∀ i, i ≤ P → h*a+i*d ≤ h*a+P*d :=
    fun i hi => Nat.add_le_add_left (Nat.mul_le_mul_right d hi) _
  rcases (minus_pf r c hq).mp (frob (S := S)) with ⟨i,_,hi,ei⟩ | ⟨_,ef⟩
  · have := top_le i hi; omega
  by_cases eq : S.F=h*a+P*d
  · exact eq
  obtain ⟨f,hf,hfd⟩ := p.step
  rcases (minus_pf r c hq).mp hf with ⟨i,_,hi,ei⟩ | ⟨_,he⟩
  · have ip : i=P := by
      by_cases hl : i<P
      · have hh := Nat.mul_le_mul_right d hl
        rw [Nat.succ_mul] at hh; omega
      omega
    subst i
    have bal := minus_balance r (i := P) (by have := c.size; omega)
    have sz := c.size
    rw [show a-P=s+1 by omega,Nat.succ_mul s b,Nat.succ_mul s n,Nat.add_mul] at bal
    have rel := r.eq
    have em : (h+1+d)*a = s*n*a := by
      rw [Nat.add_mul (h+1),Nat.succ_mul]; omega
    have hm := Nat.eq_of_mul_eq_mul_right r.aPos em
    have last : P=(h+1)*q := by
      by_cases lt : P < (h+1)*q
      · exact False.elim (c.next ⟨h+1,lt,by rw [show a-(P+1)=s by omega]; omega⟩)
      omega
    rw [Nat.succ_mul] at last
    have hh := c_peak r c (i := P-1) (by omega) (by omega)
    have ex : P*d=(P-1)*d+d := by rw [← Nat.succ_mul,show (P-1).succ=P by omega]
    exact False.elim (p.excluded 2 (by omega) (by omega) ⟨_,hh,by rw [Nat.two_mul]; omega⟩)
  omega

theorem minus_extra (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (hq : 2 ≤ q) (p : Progression S q g a d)
    (strict : h+1+d < (s+1)*n) :
    s=1 ∧ h+2+d = (s+1)*n ∧ ∃ z, B S z ∧ b=a+z := by
  have sz := c.size
  have cmp := c.cmp
  have pa := r.aPos
  have hb := r.bMem.2
  have hs := c.pos
  have top := minus_top r c hq p
  have bal := minus_balance r (i := P) (by omega)
  rw [show a-P=s+1 by omega,Nat.succ_mul s b] at bal
  have e1 : h*a+a+d*a=(h+1+d)*a := by rw [Nat.add_mul (h+1),Nat.succ_mul]
  have hsa : a ≤ s*b := by
    by_cases small : s*b < a
    · have lt := Nat.mul_le_mul_right a (show h+2+d ≤ (s+1)*n by omega)
      rw [Nat.add_mul (h+2),Nat.succ_mul (h+1),Nat.succ_mul] at lt
      have rel := r.eq
      have lc := Nat.mul_le_mul_right b hs
      rw [Nat.one_mul] at lc
      omega
    omega
  have hf : PF S (s*b-a) := (minus_pf r c hq).mpr (.inr ⟨strict,by omega⟩)
  let z := S.F-(s*b-a)
  have le := pf_le hf
  have hz : B S z := ⟨_,hf,by unfold z; omega⟩
  have ez : s*b+z=S.F+a := by unfold z; omega
  have ha := p.witness.start.2 z (pad (.cons hz .nil) (by omega))
  have he : b = a+z := by
    let k := (s+1)*n-(h+1+d)
    have hk : 1 ≤ k := by unfold k; omega
    have ek : (s+1)*n=h+1+d+k := by unfold k; omega
    rw [ek,Nat.add_mul (h+1+d)] at bal
    have eh : b=a+z+(k-1)*a := by
      have hh : k*a=(k-1)*a+a := by rw [← Nat.succ_mul,show (k-1).succ=k by omega]
      omega
    by_cases hk' : k=1
    · rw [hk'] at eh; simpa using eh
    exact False.elim (((r.layout _).mpr (.inr rfl)).2 (a+z) _ ⟨ha,by omega⟩
      ⟨multiples r.aMem.1 (k-1),Nat.mul_pos (by omega) pa⟩ eh)
  have hm : (h+2+d)*a=(s+1)*n*a := by
    rw [Nat.add_mul (h+2),Nat.succ_mul (h+1),Nat.succ_mul]; omega
  refine ⟨?_,Nat.eq_of_mul_eq_mul_right pa hm,z,hz,he⟩
  by_cases h2 : 2 ≤ s
  · have hz2 := p.witness.start.2 _ (pad (repeatStep hz 2) hq)
    exact False.elim ((b_side r c (by decide : 1 ≤ 2) h2).2
      ⟨_,hz2,by rw [Nat.two_mul,Nat.two_mul]; omega⟩)
  omega

def Two (S : Semigroup) (d : Nat) := ∀ x, B S x ↔ x=0 ∨ x=d
def Three (S : Semigroup) (d z : Nat) := ∀ x, B S x ↔ x=0 ∨ x=d ∨ x=z

theorem minus_width (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (hq : 2 ≤ q) (p : Progression S q g a d)
    (off : ¬ InAP a d (q+1) b) : P=h*q+2 := by
  have top := minus_top r c hq p
  have dp := r.dPos
  have low := c.low
  have upper : P ≤ h*q+2 := by
    by_cases lt : h*q+2 < P
    · have hh := c_peak r c (i := P-2) (by omega) (by omega)
      exact False.elim (p.excluded 2 (by omega) (by omega) ⟨_,hh,by
        rw [Nat.add_assoc,← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ P)]
        exact top.symm⟩)
    omega
  obtain ⟨f,hf,fd⟩ := p.step
  rcases (minus_pf r c hq).mp hf with ⟨i,lo,_,ei⟩ | ⟨lt,he⟩
  · have hm : (i+1)*d=P*d := by rw [Nat.succ_mul]; omega
    have := Nat.eq_of_mul_eq_mul_right dp hm
    omega
  obtain ⟨_,_,z,hz,ez⟩ := minus_extra r c hq p lt
  have hsa : s*b-a=f := by omega
  have bal := minus_balance r (i := P) (by have := c.size; omega)
  have sz := c.size
  rw [show a-P=s+1 by omega,Nat.succ_mul s b] at bal
  have rel := (minus_extra r c hq p lt).2.1
  rw [← rel,Nat.add_mul (h+2),Nat.succ_mul (h+1),Nat.succ_mul] at bal
  exact False.elim (off ⟨1,by omega,by rw [Nat.one_mul]; omega⟩)

theorem minus_B (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (hq : 2 ≤ q) (p : Progression S q g a d)
    (off : ¬ InAP a d (q+1) b) :
    (h+1+d=(s+1)*n ∧ Two S d) ∨
    (s=1 ∧ h+2+d=(s+1)*n ∧ ∃ z, b=a+z ∧ Three S d z) := by
  have top := minus_top r c hq p
  have width := minus_width r c hq p off
  have aux : ∀ y, B S y → y=0 ∨ y=d ∨
      (h+1+d < (s+1)*n ∧ s*b+y=S.F+a) := by
    rintro y ⟨f,hf,he⟩
    rcases (minus_pf r c hq).mp hf with ⟨i,lo,hi,ei⟩ | ⟨lt,ee⟩
    · by_cases hip : i=P
      · subst i; exact .inl (by omega)
      have e : P*d=i*d+d := by rw [show P=i+1 by omega,Nat.succ_mul]
      exact .inr (.inl (by omega))
    exact .inr (.inr ⟨lt,by omega⟩)
  have cmp := c.cmp
  by_cases tie : h+1+d=(s+1)*n
  · refine .inl ⟨tie,?_⟩
    intro y
    constructor
    · intro hy
      rcases aux y hy with h|h|⟨hh,_⟩
      · exact .inl h
      · exact .inr h
      omega
    rintro (rfl|rfl)
    · exact zero_B S
    · exact p.step
  have lt : h+1+d < (s+1)*n := by omega
  obtain ⟨hs,ee,z,hz,ez⟩ := minus_extra r c hq p lt
  refine .inr ⟨hs,ee,z,ez,?_⟩
  intro y
  constructor
  · intro hy
    rcases aux y hy with h|h|⟨_,ey⟩
    · exact .inl h
    · exact .inr (.inl h)
    have sz := c.size
    have bal := minus_balance r (i := P) (by omega)
    rw [show a-P=s+1 by omega,Nat.succ_mul s b,← ee,Nat.add_mul (h+2),
      Nat.succ_mul (h+1),Nat.succ_mul] at bal
    exact .inr (.inr (by omega))
  rintro (rfl|rfl|rfl)
  · exact zero_B S
  · exact p.step
  · exact hz

theorem binary_sums (h : Two S d) (hs : SumB S n x) :
    ∃ i, i ≤ n ∧ x=i*d := by
  induction hs with
  | nil => exact ⟨0,by omega,by simp⟩
  | @cons m t y hy _ ih =>
    obtain ⟨i,hi,he⟩ := ih
    rcases (h y).mp hy with rfl|rfl
    · exact ⟨i,by omega,by omega⟩
    · exact ⟨i+1,by omega,by rw [Nat.succ_mul]; omega⟩

theorem no_one (r : Minus S q a d b n) (idx : Index S q)
    (p : Progression S q g a d) (h : Two S d) : 2 ≤ n := by
  have hn := r.pos
  by_cases h1 : n=1
  · exfalso
    have rel := r.eq
    rw [h1,Nat.one_mul] at rel
    have ib : I S (q+1) b := by
      refine ⟨r.bMem.1,?_⟩
      intro x hx
      obtain ⟨i,hi,rfl⟩ := binary_sums h hx
      cases i with
      | zero => simpa using r.bMem.1
      | succ i =>
        rw [Nat.succ_mul,show b+(i*d+d)=a+i*d by omega]
        exact (p.atoms i (by omega)).1.1
    apply idx.2
    apply covers_of_atoms
    intro x hx
    rcases (r.layout x).mp hx with ⟨i,hi,rfl⟩ | he
    · exact ⟨_,_,ib,pad (repeatStep p.step (i+1)) (by omega),by rw [Nat.succ_mul]; omega⟩
    exact ⟨_,0,ib,pad .nil (Nat.zero_le _),he⟩
  omega

/-- Necessary rows A and B of Table 1. Here h denotes the table's h. -/
theorem rows_AB (r : Minus S q a d b n) (idx : Index S q) (hq : 2 ≤ q)
    (p : Progression S q g a d) (off : ¬ InAP a d (q+1) b) :
    2 ≤ n ∧ ∃ h, 2 ≤ h ∧
      ((∃ s, 1 ≤ s ∧ h+d=n*(s+1) ∧ a=(h-1)*q+s+3 ∧ Two S d) ∨
       (h+d+1=2*n ∧ a=(h-1)*q+4 ∧ ∃ z, b=a+z ∧ Three S d z)) := by
  obtain ⟨P,s,h,hh,c⟩ := cut_exists r p off hq
  have sz := c.size
  have hs := c.pos
  have width := minus_width r c hq p off
  rcases minus_B r c hq p off with ⟨he,ht⟩ | ⟨he,hb,hz⟩
  · rw [Nat.mul_comm] at he
    exact ⟨no_one r idx p ht,h+1,by omega,.inl ⟨s,hs,he,by simp; omega,ht⟩⟩
  rw [he,Nat.two_mul] at hb
  exact ⟨by omega,h+1,by omega,.inr ⟨by omega,by simp; omega,hz⟩⟩

end TraceIndex
