import Apery
namespace TraceIndex

variable {S : Semigroup} {q a b d n l m k i j t x y g : Nat}

structure Minus (S : Semigroup) (q a d b n : Nat) : Prop where
  pos : 1 ≤ n
  co : Nat.gcd a d = 1
  eq : b+d = n*a
  layout : Layout S q a d b
  aPos : 0 < a
  dPos : 0 < d

theorem Minus.aMem (r : Minus S q a d b n) : M S a :=
  ((r.layout a).mpr (.inl ⟨0,by omega,by simp⟩)).1

theorem Minus.bMem (r : Minus S q a d b n) : M S b :=
  ((r.layout b).mpr (.inr rfl)).1

theorem collected (L : Layout S q a d b) (hx : S.H x) :
    ∃ l i t, i ≤ l*q ∧ x=l*a+i*d+t*b := by
  refine induction_atoms (P := fun y => ∃ l i t, i ≤ l*q ∧ y=l*a+i*d+t*b)
    ⟨0,0,0,Nat.zero_le _,by simp⟩ ?_ ?_ hx
  · intro y hy
    rcases (L y).mp hy with ⟨i,hi,he⟩ | he
    · exact ⟨1,i,0,by simpa using Nat.le_of_lt_succ hi,by simpa using he⟩
    exact ⟨0,0,1,Nat.zero_le _,by simpa using he⟩
  · rintro y z ⟨l,i,t,hi,ei⟩ ⟨m,j,k,hj,ej⟩
    refine ⟨l+m,i+j,t+k,?_,?_⟩
    · rw [Nat.add_mul]; omega
    rw [Nat.add_mul,Nat.add_mul i j,Nat.add_mul t k]; omega

theorem minus_coords (r : Minus S q a d b n) (hx : S.H x) :
    (∃ l i, i ≤ l*q ∧ x=l*a+i*d) ∨ (∃ l t, x=l*a+t*b) := by
  obtain ⟨l,i,t,hi,he⟩ := collected r.layout hx
  have rel := r.eq
  by_cases h : t ≤ i
  · have hmul := Nat.mul_le_mul_right q (Nat.le_add_right l (t*n))
    have e : t*b+t*d = t*n*a := by rw [← Nat.mul_add,rel,Nat.mul_assoc]
    have e' : i*d = (i-t)*d+t*d := by rw [← Nat.add_mul,Nat.sub_add_cancel h]
    exact .inl ⟨l+t*n,i-t,by omega,by rw [Nat.add_mul]; omega⟩
  have e : i*b+i*d = i*n*a := by rw [← Nat.mul_add,rel,Nat.mul_assoc]
  have e' : t*b = (t-i)*b+i*b := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : i ≤ t)]
  exact .inr ⟨l+i*n,t-i,by rw [Nat.add_mul]; omega⟩

theorem minus_balance (r : Minus S q a d b n) (hi : i ≤ a) :
    (a-i)*b+d*a = (a-i)*n*a+i*d := by
  have h : (a-i)*b+(a-i)*d=(a-i)*n*a := by rw [← Nat.mul_add,r.eq,Nat.mul_assoc]
  have he : d*a=(a-i)*d+i*d := by rw [← Nat.add_mul,Nat.sub_add_cancel hi,Nat.mul_comm]
  omega

theorem sum_dvd (r : Minus S q a d b n)
    (he : l*a+i*d=m*a+t*b) : a ∣ i+t := by
  have e : t*b+t*d=t*n*a := by rw [← Nat.mul_add,r.eq,Nat.mul_assoc]
  have eq : (i+t)*d=(m+t*n)*a-l*a := by rw [Nat.add_mul,Nat.add_mul m]; omega
  have dv : a ∣ (i+t)*d := by
    rw [eq]
    exact dvd_diff (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  have h := Nat.dvd_gcd (Nat.dvd_mul_left a (i+t)) dv
  rwa [Nat.gcd_mul_left,r.co,Nat.mul_one] at h

theorem pure_C (L : Layout S q a d b) (hi : i ≤ l*q) :
    S.H (l*a+i*d) := by
  induction l generalizing i with
  | zero =>
    rw [Nat.zero_mul] at hi
    simpa [show i=0 by omega] using S.zero
  | succ l ih =>
    rw [Nat.succ_mul] at hi
    let t := min i q
    have ht : t ≤ q := Nat.min_le_right _ _
    have hh := S.add (ih (i := i-t) (by unfold t; omega))
      (((L _).mpr (.inl ⟨t,by omega,rfl⟩)).1.1)
    have e : i*d=(i-t)*d+t*d := by rw [← Nat.add_mul,show i-t+t=i by unfold t; omega]
    rw [Nat.succ_mul,show l*a+a+i*d=l*a+(i-t)*d+(a+t*d) by omega]
    exact hh

theorem minus_membership (r : Minus S q a d b n) (hi : i < a) :
    S.H (l*a+i*d) ↔ i ≤ l*q ∨ (a-i)*n ≤ l+d := by
  have eb := minus_balance r (Nat.le_of_lt hi)
  constructor
  · intro h
    rcases minus_coords r h with ⟨m,j,hj,he⟩ | ⟨m,t,he⟩
    · exact .inl (Nat.le_trans (small_index r.co hi he)
        (Nat.le_trans hj (Nat.mul_le_mul_right q (normal_le r.co hi he))))
    by_cases h0 : i = 0
    · exact .inl (by omega)
    have ht := Nat.le_of_dvd (by omega : 0 < i+t) (sum_dvd r he)
    have hmul := Nat.mul_le_mul_right b (show a-i ≤ t by omega)
    right
    apply cancel_le _ r.aPos
    rw [Nat.add_mul]; omega
  · rintro (h|h)
    · exact pure_C r.layout h
    have hmul := Nat.mul_le_mul_right a h
    rw [Nat.add_mul] at hmul
    have hh := S.add (multiples r.bMem.1 (a-i))
      (multiples r.aMem.1 (l+d-(a-i)*n))
    rw [sub_times (l+d),Nat.add_mul l] at hh
    rwa [show l*a+i*d=(a-i)*b+(l*a+d*a-(a-i)*n*a) by omega]


/-- The two types of pure representatives, before comparing endpoints. -/
theorem ap_pure (r : Minus S q a d b n) (hx : Ap S a x) :
    (∃ l i, i < a ∧ i ≤ l*q ∧ x=l*a+i*d) ∨ (∃ t, t < a ∧ x=t*b) := by
  rcases minus_coords r hx.1 with ⟨l,i,hi,he⟩ | ⟨l,t,he⟩
  · by_cases ia : i < a
    · exact .inl ⟨l,i,ia,hi,he⟩
    have hd := r.dPos
    have hh := S.add (pure_C r.layout (l := l) (i := i-a) (by omega))
      (multiples r.aMem.1 (d-1))
    have e : i*d = (i-a)*d+((d-1)*a+a) := by
      rw [← Nat.succ_mul,show (d-1).succ=d by omega,Nat.mul_comm d a,
          ← Nat.add_mul,Nat.sub_add_cancel (by omega : a ≤ i)]
    exact False.elim (hx.2 ⟨_,hh,by omega⟩)
  · cases l with
    | succ l =>
      rw [Nat.succ_mul] at he
      exact False.elim (hx.2 ⟨_,S.add (multiples r.aMem.1 l) (multiples r.bMem.1 t),by omega⟩)
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add] at he
      by_cases ta : t < a
      · exact .inr ⟨t,ta,he⟩
      have hb := r.bMem.2
      have hh := S.add (multiples r.bMem.1 (t-a)) (multiples r.aMem.1 (b-1))
      have e : t*b = (t-a)*b+((b-1)*a+a) := by
        rw [← Nat.succ_mul,show (b-1).succ=b by omega,Nat.mul_comm b a,
            ← Nat.add_mul,Nat.sub_add_cancel (by omega : a ≤ t)]
      exact False.elim (hx.2 ⟨_,hh,by omega⟩)

theorem mixed_out (r : Minus S q a d b n) (hi : i ≤ q) :
    ¬ Ap S a (b+(a+i*d)) := by
  intro h
  cases i with
  | zero => exact h.2 ⟨b,r.bMem.1,by simp⟩
  | succ i =>
    have hq := Nat.mul_le_mul_right q r.pos
    rw [Nat.one_mul] at hq
    have he := r.eq
    exact h.2 ⟨_,pure_C r.layout (i := i) (l := n) (by omega),
      by rw [Nat.succ_mul]; omega⟩

theorem pure_b_ap (r : Minus S q a d b n) (ht : 0 < t) (ta : t ≤ a) :
    Ap S a (t*b) ↔ ∀ l, a-t ≤ l*q → t*n ≤ l+d := by
  have eb := minus_balance r (i := a-t) (by omega)
  rw [show a-(a-t)=t by omega] at eb
  constructor
  · intro h l hi
    by_cases le : t*n ≤ l+d
    · exact le
    have mul := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge le) r.aPos
    rw [Nat.add_mul] at mul
    have eq : t*n = l+d+(t*n-(l+d)-1)+1 := by omega
    have ee := congrArg (fun z => z*a) eq
    change t*n*a=(l+d+(t*n-(l+d)-1)+1)*a at ee
    rw [Nat.succ_mul,Nat.add_mul (l+d),Nat.add_mul l] at ee
    exact False.elim (h.2 ⟨_,S.add (pure_C r.layout hi)
      (multiples r.aMem.1 (t*n-(l+d)-1)),by omega⟩)
  · intro test
    refine ⟨multiples r.bMem.1 _,?_⟩
    rintro ⟨y,hy,he⟩
    rcases minus_coords r hy with ⟨l,i,hi,ei⟩ | ⟨l,k,ek⟩
    · have div := sum_dvd r (l := l+1) (i := i) (m := 0) (t := t)
        (by rw [Nat.succ_mul,Nat.zero_mul]; omega)
      have it := Nat.le_of_dvd (by omega : 0 < i+t) div
      have mul := Nat.mul_le_mul_right a (test l (by omega))
      rw [Nat.add_mul] at mul
      have cmp := Nat.mul_le_mul_right d (show a-t ≤ i by omega)
      have := r.aPos
      omega
    have pa := r.aPos
    have kt : k < t := by
      by_cases h : t ≤ k
      · have := Nat.mul_le_mul_right b h
        omega
      omega
    have cop : Nat.gcd a b = 1 := by
      have dv : Nat.gcd a b ∣ d := by
        apply (Nat.dvd_add_iff_right (Nat.gcd_dvd_right a b)).mpr
        rw [r.eq]
        exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _)
      have h := Nat.dvd_gcd (Nat.gcd_dvd_left a b) dv
      rw [r.co] at h
      exact Nat.eq_one_of_dvd_one h
    have hlt : t-k < a := by
      by_cases ha : t-k < a
      · exact ha
      have et : t=a := by omega
      have h0 := test 0 (by omega)
      rw [et,Nat.mul_comm a n, Nat.zero_add,← r.eq] at h0
      have := r.bMem.2
      omega
    have neq := small_index cop hlt (l := 0) (m := l+1) (j := 0)
      (by rw [Nat.zero_mul,sub_times,Nat.succ_mul,Nat.zero_mul]; omega)
    omega


/-- The transition point P from §3.1, with ties assigned to A. -/
def Left (a q n d i : Nat) := ∃ l, i ≤ l*q ∧ l+d ≤ (a-i)*n

theorem left_down (h : Left a q n d i) (hj : j ≤ i) : Left a q n d j := by
  obtain ⟨l,hi,he⟩ := h
  have := Nat.mul_le_mul_right n (show a-i ≤ a-j by omega)
  exact ⟨l,by omega,by omega⟩

theorem minus_cut (r : Minus S q a d b n) (p : Progression S q g a d)
    (off : ¬ InAP a d (q+1) b) (hq : 2 ≤ q) :
    ∃ P, q+1 ≤ P ∧ P+1 < a ∧ Left a q n d P ∧ ¬ Left a q n d (P+1) := by
  have nq : q+1 < a := by
    by_cases h : a ≤ q+1
    · have ha := r.aPos
      have hm := S.add (pure_C r.layout (l := 1) (i := q+1-a) (by rw [Nat.one_mul]; omega))
        (multiples r.aMem.1 d)
      rw [Nat.one_mul,Nat.mul_comm d a,Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel h] at hm
      exact False.elim (p.missing hm)
    omega
  have left : Left a q n d (q+1) := by
    have bad : ¬ S.H (1*a+(q+1)*d) := by rw [Nat.one_mul]; exact p.missing
    rw [minus_membership r nq] at bad
    exact ⟨2,by rw [Nat.two_mul]; omega,by omega⟩
  have right : ¬ Left a q n d (a-1) := by
    rintro ⟨l,hl,hle⟩
    rw [show a-(a-1)=1 by omega,Nat.one_mul] at hle
    have rel := r.eq
    have hd := r.dPos
    have eb := minus_balance r (i := a-1) (by omega)
    rw [show a-(a-1)=1 by omega,Nat.one_mul,Nat.one_mul] at eb
    have cmp := Nat.mul_le_mul_right a (show d ≤ n by omega)
    have e : b = (n-d)*a+(a-1)*d := by rw [sub_times]; omega
    have hi := Nat.mul_le_mul_right q (show l ≤ n-d by omega)
    have hlp : 0 < l := by
      by_cases hz : l = 0
      · rw [hz,Nat.zero_mul] at hl; omega
      omega
    have := too_many p ((r.layout b).mpr (.inr rfl)) off (by omega) e
    omega
  obtain ⟨k,hk,hmin⟩ := least (P := fun i => ¬ Left a q n d i) right
  have h1 := hmin _ right
  have h2 : q+1 < k := Nat.lt_of_not_ge (fun h => hk (left_down left h))
  refine ⟨k-1,by omega,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
  exact Classical.byContradiction (fun h => by have := hmin (k-1) h; omega)

end TraceIndex
