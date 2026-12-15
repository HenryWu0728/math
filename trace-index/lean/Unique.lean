import Families
namespace TraceIndex
variable {S : Semigroup} {q a b d x y z a' d' b' h h' n n' s s' p p' L L' : Nat}

theorem least_offset (hq : 2 ≤ q) (f : Family S q a d b)
    (hx : B S x) (px : 0<x) : d ≤ x := by
  have V := sufficiency hq f
  cases table_mode hq f.positive V.layout V.table with
  | binary ht => have := (ht x).mp hx; omega
  | fixed ht dz _ _ _ | moving ht dz _ _ _ =>
    have := (ht x).mp hx; omega

theorem start_le (hq : 2 ≤ q) (v : Verified S q a d b)
    (v' : Verified S q a' d b') : a' ≤ a := by
  have dp := v.simple.2.1
  by_cases h : a < a'
  · have one := ((v.layout a).mpr (.inl ⟨0,by omega,by simp⟩))
    have e : a=b' := by
      rcases (v'.layout a).mp one with ⟨i,_,hi⟩|he
      · omega
      exact he
    have two := ((v.layout (a+d)).mpr (.inl ⟨1,by omega,by simp⟩))
    have e' : a'=a+d := by
      rcases (v'.layout _).mp two with ⟨i,_,hi⟩|he
      · by_cases h0 : i=0
        · rw [h0,Nat.zero_mul] at hi; omega
        have := Nat.mul_le_mul_right d (show 1 ≤ i by omega)
        rw [Nat.one_mul] at this
        omega
      omega
    have run : Run S d (q+1) a := by
      intro i hi
      cases i with
      | zero => simpa using one.1
      | succ i =>
        rw [Nat.succ_mul,show a+(i*d+d)=a'+i*d by omega]
        exact ((v'.layout _).mpr (.inl ⟨i,by omega,rfl⟩)).1
    exfalso
    apply v.index.2
    apply covers_of_atoms
    intro t ht
    rw [trace_runs v.simple (by omega : 1 ≤ q+1)]
    rcases (v'.layout _).mp ht with ⟨i,hi,et⟩ | et
    · exact ⟨a,i+1,run,by omega,by rw [Nat.succ_mul]; omega⟩
    exact ⟨a,0,run,by omega,by rw [Nat.zero_mul]; omega⟩
  omega

theorem parameters_unique (hq : 2 ≤ q) (f : Family S q a d b)
    (f' : Family S q a' d' b') : a=a' ∧ d=d' ∧ b=b' := by
  have v := sufficiency hq f
  have v' := sufficiency hq f'
  have ed := Nat.le_antisymm (least_offset hq f v'.simple.1 f'.positive)
    (least_offset hq f' v.simple.1 f.positive)
  subst d'
  have ea := Nat.le_antisymm (start_le hq v' v) (start_le hq v v')
  subst a'
  rcases (v'.layout b).mp ((v.layout b).mpr (.inr rfl)) with h|h
  · exact False.elim (v.outside h)
  exact ⟨rfl,rfl,h⟩

theorem minus_parameters_unique (pa : 0<a) (hq : 2 ≤ q) (hh : 2 ≤ h) (hh' : 2 ≤ h') (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (eb : b+d=n*a) (eb' : b+d=n'*a)
    (e : a=(h-1)*q+s+3) (e' : a=(h'-1)*q+s'+3)
    (r : h+d=n*(s+1) ∨ (s=1 ∧ h+d+1=2*n))
    (r' : h'+d=n'*(s'+1) ∨ (s'=1 ∧ h'+d+1=2*n')) :
    n=n' ∧ h=h' ∧ s=s' := by
  have en := Nat.eq_of_mul_eq_mul_right pa (eb.symm.trans eb')
  subst n'
  have u : ∀ i j k t, 2 ≤ j → 1 ≤ k → a=(i-1)*q+k+3 → a=(j-1)*q+t+3 →
      (i+d=n*(k+1) ∨ (k=1 ∧ i+d+1=2*n)) →
      (j+d=n*(t+1) ∨ (t=1 ∧ j+d+1=2*n)) → i ≤ j := by
    intro i j k t hj0 hk0 ei ej hi hj
    by_cases gt : j<i
    · have := Nat.mul_lt_mul_of_pos_right (show j-1 < i-1 by omega) (show 0<q by omega)
      have hle : k ≤ t := by omega
      have hm := Nat.mul_le_mul_left n (show k+1 ≤ t+1 by omega)
      rcases hi with hi|⟨hk,hi⟩ <;> rcases hj with hj|⟨ht,hj⟩
      · omega
      · omega
      · rw [hk,Nat.mul_two] at hm; omega
      · omega
    omega
  have eq := Nat.le_antisymm (u _ _ _ _ hh' hs e e' r r') (u _ _ _ _ hh hs' e' e r' r)
  subst h'
  exact ⟨rfl,rfl,by omega⟩

theorem plus_parameter_unique (pa : 0<a)
    (eb : b=p*a+(p*q+1)*d) (eb' : b=p'*a+(p'*q+1)*d) : p=p' := by
  rw [Nat.succ_mul,Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add] at eb eb'
  exact Nat.eq_of_mul_eq_mul_right (show 0<a+q*d by omega) (by omega : p*(a+q*d)=p'*(a+q*d))

theorem plus_not_minus (co : Nat.gcd a d=1) (big : p*q+2<a)
    (eb : b=p*a+(p*q+1)*d) (eb' : b+d=n*a) : False := by
  have he : p*a+(p*q+2)*d=n*a+0*d := by
    rw [Nat.succ_mul (p*q+1),Nat.zero_mul]; omega
  have := small_index co big he
  omega
end TraceIndex
