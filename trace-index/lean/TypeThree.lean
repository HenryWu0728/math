import Realize
namespace TraceIndex
variable {S : Semigroup} {q g a b d i j k x y n p h s L e : Nat}

def Row3 (q a d b : Nat) :=
  (∃ n h, 2 ≤ n ∧ 2 ≤ h ∧ b+d=n*a ∧ h+d+1=2*n ∧ a=(h-1)*q+4) ∨
  (∃ p, 2 ≤ p ∧ b=p*a+(p*q+1)*d ∧ a=2*((p-1)*q+2))

theorem Row3.parameters (r : Row3 q a d b) : Parameters q a d b := by
  rcases r with ⟨n,h,hn,hh,eb,he,ea⟩|⟨p,hp,eb,ea⟩
  · exact .B hn hh eb he ea
  exact .C hp eb ea

theorem size_C (hp : 2≤p) (ea : a=2*((p-1)*q+2)) : p*q+2<a := by
  have eq : (p-1)*q+q=p*q := by rw [← Nat.succ_mul,show (p-1).succ=p by omega]
  have := Nat.mul_le_mul_right q hp
  omega

theorem Row3.not_A (r : Row3 q a d b) (hq : 2≤q) (co : Nat.gcd a d=1)
    (hh : 2≤h) (hs : 1≤s) (eb : b+d=n*a)
    (he : h+d=n*(s+1)) (ea : a=(h-1)*q+s+3) : False := by
  rcases r with ⟨m,t,_,ht,em,et,ea'⟩|⟨p,hp,ec,ea'⟩
  · obtain ⟨rfl,rfl,rfl⟩ := minus_parameters_unique (by omega : 0<a) hq hh ht hs
      (by omega : 1≤1) eb em ea (by omega) (.inl he) (.inr ⟨rfl,et⟩)
    rw [Nat.mul_two] at he; omega
  exact plus_not_minus co (size_C hp ea') ec eb

theorem Row3.not_D (r : Row3 q a d b) (hq : 2≤q) (co : Nat.gcd a d=1)
    (hp : 2≤p) (hl : 1≤L) (eb : b=p*a+(p*q+1)*d)
    (ea : a=L*(p*q+1)+(p-1)*q+3) : False := by
  have := Nat.mul_le_mul_right (p*q+1) hl
  rw [Nat.one_mul] at this
  have eq : (p-1)*q+q=p*q := by rw [← Nat.succ_mul,show (p-1).succ=p by omega]
  rcases r with ⟨n,h,_,_,em,_,_⟩|⟨m,_,ec,ea'⟩
  · exact plus_not_minus co (by omega : p*q+2<a) eb em
  obtain rfl := plus_parameter_unique (by omega : 0<a) eb ec
  omega

theorem type_three_iff (hq : 2≤q) (f : Family S q a d b) :
    Count (B S) 3 ↔ Row3 q a d b := by
  have v := sufficiency hq f
  have dp := f.positive
  have pa := ((v.layout _).mpr (.inl ⟨0,by omega,by simp⟩) : Atom S a).1.2
  cases v.table with
  | A hn hh hs eb he ea ht =>
    exact ⟨fun h => by have := count_unique h (count_two dp ht); omega,
      fun r => False.elim (r.not_A hq f.coprime hh hs eb he ea)⟩
  | D hp hl eb ea ht =>
    exact ⟨fun h => by have := count_unique h (count_two dp ht); omega,
      fun r => False.elim (r.not_D hq f.coprime hp hl eb ea)⟩
  | @B' n h z hn hh eb he ea ez ht =>
    have le := Nat.mul_le_mul_right a hn
    have bd := Nat.mul_le_mul_right (n-1) (show 4≤a by omega)
    have eq : a*(n-1)+a=n*a := by
      rw [← Nat.mul_succ,show (n-1).succ=n by omega,Nat.mul_comm]
    exact ⟨fun _ => .inl ⟨n,h,hn,hh,eb,he,ea⟩,fun _ => count_three dp (by omega) ht⟩
  | @C p hp eb ea ht =>
    refine ⟨fun _ => .inr ⟨p,hp,eb,ea⟩,fun _ => count_three dp ?_ ht⟩
    unfold extra
    have := Nat.mul_le_mul_right d (show 2≤(p-1)*q+2 by omega)
    omega

theorem mult_three (hq : 2≤q) (f : Family S q a d b) (r : Row3 q a d b) :
    LeastPos S a := by
  have v := sufficiency hq f
  have ma := ((v.layout a).mpr (.inl ⟨0,by omega,by simp⟩)).1
  have pa := ma.2
  have le : a≤b := by
    rcases r with ⟨n,h,hn,hh,eb,he,ea⟩|⟨p,hp,eb,ea⟩
    · have bd := Nat.mul_le_mul_right (n-1) (show 4≤a by omega)
      have eq : a*(n-1)+a=n*a := by
        rw [← Nat.mul_succ,show (n-1).succ=n by omega,Nat.mul_comm]
      omega
    have := Nat.mul_le_mul_right a hp
    omega
  exact ⟨ma,fun x h => by have := words_lower ((f.generated _).mp h.1) h.2; omega⟩

end TraceIndex
