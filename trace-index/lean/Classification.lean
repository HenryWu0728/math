import RowsCD
namespace TraceIndex
variable {S : Semigroup} {q a b d g x n h t z : Nat} {G : List Nat}

/-- Table 1. The offset information is included in each row. -/
inductive Table (S : Semigroup) (q a d b : Nat) : Prop
  | A {n h s} : 2 ≤ n → 2 ≤ h → 1 ≤ s → b+d=n*a →
      h+d=n*(s+1) → a=(h-1)*q+s+3 → Two S d → Table S q a d b
  | B' {n h z} : 2 ≤ n → 2 ≤ h → b+d=n*a → h+d+1=2*n →
      a=(h-1)*q+4 → b=a+z → Three S d z → Table S q a d b
  | C {p} : 2 ≤ p → b=p*a+(p*q+1)*d → a=2*((p-1)*q+2) →
      Three S d (extra (p-1) q a d) → Table S q a d b
  | D {p L} : 2 ≤ p → 1 ≤ L → b=p*a+(p*q+1)*d →
      a=L*(p*q+1)+(p-1)*q+3 → Two S d → Table S q a d b

structure Data (S : Semigroup) (q g a d b : Nat) : Prop where
  qpos : 2 ≤ q
  progression : Progression S q g a d
  outside : ¬ InAP a d (q+1) b
  layout : Layout S q a d b
  co : Nat.gcd a d = 1
  table : Table S q a d b

theorem necessity (idx : Index S q) (hq : 2 ≤ q)
    (hG : Atoms S G) (hv : G.length = q+2) : ∃ g a d b, Data S q g a d b := by
  obtain ⟨g,a,d,b,w,off,L⟩ := one_exception idx hq hG hv
  obtain ⟨co,h⟩ := dichotomy idx hq w L off
  refine ⟨g,a,d,b,hq,w,off,L,co,?_⟩
  rcases h with ⟨_,n,hn,en⟩|⟨_,p,hp,ep⟩
  · have r : Minus S q a d b n := ⟨hn,co,en,L,w.witness.positive,w.pos⟩
    obtain ⟨nn,h,hh,hcases⟩ := rows_AB r idx hq w off
    rcases hcases with ⟨s,hs,eq,ea,ht⟩|⟨eb,ea,z,ez,ht⟩
    · exact .A nn hh hs en eq ea ht
    · exact .B' nn hh en eb ea ez ht
  have r : Plus S q a d b p := ⟨hp,co,ep,L,w.witness.positive,w.pos⟩
  rcases rows_CD r hq w off with ⟨ea,ht⟩|⟨l,hl,ea,ht⟩
  · exact .C hp ep ea ht
  · exact .D hp hl ep ea ht

/-- A third offset either occurs at the start or travels along the progression. -/
inductive Mode (S : Semigroup) (q a d b : Nat) : Prop
  | binary : Two S d → Mode S q a d b
  | fixed {z} : Three S d z → d < z → b=a+z →
      S.H (z+d) → (∃ y, S.H y ∧ z+z=2*d+y) → Mode S q a d b
  | moving {z} : Three S d z → d < z → b=a+(z+(q-1)*d) →
      S.H (z+z) → (∃ y, S.H y ∧ z=2*d+y) → Mode S q a d b

theorem table_mode (hq : 2 ≤ q) (dp : 0<d)
    (lay : Layout S q a d b) (tab : Table S q a d b) : Mode S q a d b := by
  have ha' := ((lay a).mpr (.inl ⟨0,by omega,by simp⟩)).1
  have pa := ha'.2
  have ha := ha'.1
  have last := ((lay (a+q*d)).mpr (.inl ⟨q,by omega,rfl⟩)).1.1
  cases tab with
  | A _ _ _ _ _ _ ht | D _ _ _ _ ht => exact .binary ht
  | @B' n h z hn hh eb he ea ez ht =>
    have hm : (h-1)*a+(h-1)*(q*d)+2*d=z+z := by
      have eq := congrArg (fun x : Nat => x*a) he
      change (h+d+1)*a=2*n*a at eq
      have e1 : h=(h-1)+1 := by omega
      have e2 : d*a=(h-1)*(q*d)+4*d := by
        rw [Nat.mul_comm d a,ea,Nat.add_mul,Nat.mul_assoc]
      rw [Nat.succ_mul,Nat.add_mul h, Nat.mul_assoc 2, Nat.two_mul] at eq
      have e3 : (h-1)*a+a=h*a := by rw [← Nat.succ_mul,show (h-1).succ=h by omega]
      omega
    have hp := Nat.mul_pos (show 0<h-1 by omega) pa
    refine .fixed ht (by omega) ez ?_ ⟨_,multiples last (h-1),?_⟩
    · have e : z+d=(n-1)*a := by
        have en : (n-1)*a+a=n*a := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
        omega
      rw [e]; exact multiples ha _
    rw [Nat.mul_add]; omega
  | @C p hp eb ea ht =>
    let z := extra (p-1) q a d
    have pm := Nat.mul_pos (show 0<p-1 by omega) pa
    have em : (p-1)*q+q=p*q := by rw [← Nat.succ_mul,show (p-1).succ=p by omega]
    have ep : (p-1)*a+a=p*a := by rw [← Nat.succ_mul,show (p-1).succ=p by omega]
    have ez : z=2*d+(p-1)*(a+q*d) := by
      unfold z extra
      rw [Nat.add_mul,Nat.mul_add (p-1),Nat.mul_assoc]
      omega
    have he : z+z=(2*(p-1)+d)*a := by
      unfold z extra
      have hd : d*a=2*(((p-1)*q+2)*d) := by rw [Nat.mul_comm d a,ea,Nat.mul_assoc]
      rw [Nat.add_mul (2*(p-1)),Nat.mul_assoc]; omega
    refine .moving ht ?_ ?_ (by rw [he]; exact multiples ha _) ⟨_,multiples last (p-1),ez⟩
    · change d < z; rw [ez]; omega
    · unfold extra
      rw [Nat.add_assoc ((p-1)*a),← Nat.add_mul ((p-1)*q+2),
        show (p-1)*q+2+(q-1)=p*q+1 by omega]
      omega

theorem mode (D : Data S q g a d b) : Mode S q a d b :=
  table_mode D.qpos D.progression.pos D.layout D.table
end TraceIndex
