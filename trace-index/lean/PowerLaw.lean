import Fixed
namespace TraceIndex
variable {S : Semigroup} {q a b d : Nat}

/-- All four parts of Theorem 5.1, with first stabilization included. -/
inductive PowerLaw (S : Semigroup) (q a d b : Nat) : Prop
  | rowA {n h s} : 2 ≤ n → 2 ≤ h → 1 ≤ s → b+d=n*a →
      h+d=n*(s+1) → a=(h-1)*q+s+3 → Two S d →
      (FirstStable S (a-1-d/n) ∧ ∀ j x, Minimal S j x ↔ Line d (min j (a-1-d/n)) x) →
      PowerLaw S q a d b
  | rowB {n h z} : 2 ≤ n → 2 ≤ h → b+d=n*a → h+d+1=2*n →
      a=(h-1)*q+4 → b=a+z → Three S d z →
      (FirstStable S (fixedRho a n d) ∧ ∀ j x, 1 ≤ j →
        (Minimal S j x ↔ Line d (min j (fixedRho a n d)) x ∨
         ((n ≤ d+1 ∨ j < (n-1)*q+3) ∧ x=z))) → PowerLaw S q a d b
  | rowC {p} : 2 ≤ p → b=p*a+(p*q+1)*d → a=2*((p-1)*q+2) →
      Three S d (extra (p-1) q a d) →
      (FirstStable S (a-1) ∧ ∀ j x, 1 ≤ j →
        (Minimal S j x ↔ Line d (min j (a-1)) x ∨
          (j ≤ (p-1)*q+2 ∧ x=extra (p-1) q a d+(j-1)*d))) → PowerLaw S q a d b
  | rowD {p L} : 2 ≤ p → 1 ≤ L → b=p*a+(p*q+1)*d →
      a=L*(p*q+1)+(p-1)*q+3 → Two S d →
      (FirstStable S (a-1) ∧ ∀ j x, Minimal S j x ↔ Line d (min j (a-1)) x) →
      PowerLaw S q a d b

theorem theorem_5_1 (hq : 2 ≤ q) (f : Family S q a d b) : PowerLaw S q a d b := by
  have dp := f.positive
  have co := f.coprime
  have v := sufficiency hq f
  have lay := v.layout
  have ha' := ((lay a).mpr (.inl ⟨0,by omega,by simp⟩)).1
  have pa := ha'.2
  have ha := ha'.1
  have last := ((lay (a+q*d)).mpr (.inl ⟨q,by omega,rfl⟩)).1.1
  cases v.table with
  | @A n h s hn hh hs eb he ea ht =>
    have le := Nat.mul_le_mul_left n (show s+1+1 ≤ a by omega)
    rw [Nat.mul_succ] at le
    exact .rowA hn hh hs eb he ea ht (row_A_powers
      ⟨by omega,co,eb,lay,pa,dp⟩ ht (by omega))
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
    refine .rowB hn hh eb he ea ez ht (fixed_all ⟨⟨by omega,co,eb,lay,pa,dp⟩,hq,hn,hh,ea,he,ez,ht⟩ ?_ ⟨_,multiples last (h-1),?_⟩)
    · have e : z+d=(n-1)*a := by
        have en : (n-1)*a+a=n*a := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
        omega
      rw [e]; exact multiples ha _
    rw [Nat.mul_add]; omega
  | @C p hp eb ea ht =>
    let z := extra (p-1) q a d
    have pm := Nat.mul_pos (show 0<p-1 by omega) pa
    have ez : z=2*d+(p-1)*(a+q*d) := by
      unfold z extra
      rw [Nat.add_mul,Nat.mul_add (p-1),Nat.mul_assoc]
      omega
    have he : z+z=(2*(p-1)+d)*a := by
      unfold z extra
      have hd : d*a=2*(((p-1)*q+2)*d) := by rw [Nat.mul_comm d a,ea,Nat.mul_assoc]
      rw [Nat.add_mul (2*(p-1)),Nat.mul_assoc]; omega

    refine .rowC hp eb ea ht (moving_all ⟨hp,co,eb,lay,pa,dp⟩ hq rfl ea rfl ht
      ?_ (by rw [he]; exact multiples ha _) ⟨_,multiples last (p-1),ez⟩)
    change d < z
    rw [ez]; omega
  | @D p L hp hl eb ea ht =>
    have le := Nat.mul_le_mul_right (p*q+1) hl
    rw [Nat.one_mul] at le
    exact .rowD hp hl eb ea ht (row_D_powers ⟨hp,co,eb,lay,pa,dp⟩ (by omega) ht)
end TraceIndex
