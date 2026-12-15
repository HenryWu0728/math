import Radical
namespace TraceIndex
variable {S : Semigroup} {e d q v m i n l x y z g : Nat} {G : List Nat}

theorem ar_layout (ar : Arithmetic S e d (q+1)) : Layout S q e d e := by
  intro x
  rw [ar x]
  exact ⟨Or.inl,fun h => h.elim id (by rintro rfl; exact ⟨0,by omega,by simp⟩)⟩

theorem ar_coords (ar : Arithmetic S e d (q+1)) (hx : S.H x) :
    ∃ l i, i ≤ l*q ∧ x=l*e+i*d := by
  obtain ⟨l,i,t,hi,ex⟩ := collected (ar_layout ar) hx
  have := Nat.mul_le_mul_right q (show l ≤ l+t by omega)
  exact ⟨l+t,i,by omega,by rw [Nat.add_mul]; omega⟩

theorem ar_membership (ar : Arithmetic S e d (q+1)) (hi : i<e) :
    S.H (l*e+i*d) ↔ i ≤ l*q := by
  refine ⟨?_,pure_C (ar_layout ar)⟩
  intro h
  obtain ⟨m,j,hj,he⟩ := ar_coords ar h
  have co := coprime_of_atoms (ar_layout ar) (Nat.gcd_dvd_left _ _)
  have := small_index co hi he
  have := Nat.mul_le_mul_right q (normal_le co hi he)
  omega

theorem ar_pf (ar : Arithmetic S e d (q+1)) (hq : 1 ≤ q) (he : 1<e)
    (lo : l*q < e-1) (hi : e-1 ≤ (l+1)*q) :
    PF S x ↔ ∃ i, l*q<i ∧ i<e ∧ x=l*e+i*d := by
  have me := ((ar_layout ar e).mpr (.inr rfl)).1
  have co := coprime_of_atoms (ar_layout ar) (Nat.gcd_dvd_left _ _)
  have dp : 0<d := by
    by_cases hz : d=0
    · rw [hz,Nat.gcd_zero_right] at co; omega
    omega
  constructor
  · intro hx
    obtain ⟨k,i,hk,eq⟩ := ar_coords ar (hx.2 e me)
    have lt : i<e := by
      by_cases h : e≤i
      · have hh := S.add (pure_C (ar_layout ar) (i := i-e) (l:=k) (by omega))
          (multiples me.1 (d-1))
        have e' : i*d=(i-e)*d+(d-1)*e+e := by
          rw [Nat.add_assoc,← Nat.succ_mul,show (d-1).succ=d by omega,
            Nat.mul_comm d e,← Nat.add_mul,Nat.sub_add_cancel h]
        exact False.elim (hx.1 (by rw [show x=k*e+(i-e)*d+(d-1)*e by omega]; exact hh))
      omega
    cases k with
    | zero => simp at hk; rw [hk] at eq; simp at eq; omega
    | succ k =>
      rw [Nat.succ_mul] at eq
      have ex : x=k*e+i*d := by omega
      have lower : k*q < i := Nat.lt_of_not_ge (fun h =>
        hx.1 (by rw [ex]; exact pure_C (ar_layout ar) h))
      have kl : k ≤ l := Nat.le_of_not_gt (fun bad => by
        have := Nat.mul_le_mul_right q (show l+1 ≤ k from bad); omega)
      by_cases eqkl : k=l
      · subst k; exact ⟨i,lower,lt,ex⟩
      have step := Nat.mul_le_mul_right q (show k+1 ≤ l by omega)
      let j := (k+1)*q+1-i
      have jj : j ≤ q := by unfold j; rw [Nat.succ_mul]; omega
      have ij : i+j=(k+1)*q+1 := by unfold j; omega
      have hh := hx.2 _ (((ar _).mpr ⟨j,by omega,rfl⟩).1)
      rw [show x+(e+j*d)=(k+1)*e+(i+j)*d by rw [Nat.succ_mul,Nat.add_mul]; omega,
        ar_membership ar (by omega)] at hh
      omega
  rintro ⟨i,li,lt,rfl⟩
  refine ⟨by rw [ar_membership ar lt]; omega,?_⟩
  intro t ht
  apply by_atoms _ ht
  intro u hu
  obtain ⟨j,hj,rfl⟩ := (ar _).mp hu
  rw [show l*e+i*d+(e+j*d)=(l+1)*e+(i+j)*d by rw [Nat.succ_mul,Nat.add_mul]; omega]
  by_cases h : i+j < e
  · exact pure_C (ar_layout ar) (by omega)
  have bound := Nat.mul_le_mul_right q (show 1 ≤ l+1 by omega)
  rw [Nat.one_mul] at bound
  have hh := S.add (pure_C (ar_layout ar) (l := l+1) (i := i+j-e) (by omega))
    (multiples me.1 d)
  rw [Nat.mul_comm d e,Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel (by omega : e ≤ i+j)] at hh
  exact hh

theorem ar_steps (ar : Arithmetic S e d (q+1)) (hq : 1 ≤ q) (he : 1<e)
    (positive : ∃ x, B S x ∧ 0<x) :
    B S d ∧ ∀ x, B S x → ∃ i, x=i*d := by
  have mul := Nat.mul_le_mul_left e hq
  rw [Nat.mul_one] at mul
  obtain ⟨k,hk,hm⟩ := least (P := fun k => e-1 ≤ k*q) (x:=e) (by omega)
  cases k with
  | zero => rw [Nat.zero_mul] at hk; omega
  | succ l =>
    have lo : l*q < e-1 := Nat.lt_of_not_ge (fun hh => by have := hm _ hh; omega)
    have pf := fun x => ar_pf (x:=x) ar hq he lo hk
    obtain ⟨i,_,hi,ei⟩ := (pf _).mp (frob (S:=S))
    have le := pf_le ((pf _).mpr ⟨e-1,lo,by omega,rfl⟩)
    have := Nat.mul_le_mul_right d (show i ≤ e-1 by omega)
    have top : S.F=l*e+(e-1)*d := by omega
    constructor
    · obtain ⟨x,⟨f,hf,ef⟩,px⟩ := positive
      obtain ⟨j,lj,je,ej⟩ := (pf _).mp hf
      have jj : j<e-1 := by
        by_cases hh : j=e-1
        · rw [hh] at ej; omega
        omega
      exact ⟨_,(pf _).mpr ⟨e-2,by omega,by omega,rfl⟩,
        by rw [Nat.add_assoc,← Nat.succ_mul,show (e-2).succ=e-1 by omega]; exact top.symm⟩
    rintro y ⟨f,hf,ef⟩
    obtain ⟨j,_,je,ej⟩ := (pf _).mp hf
    have e' : j*d+(e-1-j)*d=(e-1)*d := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    exact ⟨e-1-j,by omega⟩

theorem rad_repeat (h : Rad S d) (hj : 1 ≤ j) (le : j ≤ i) :
    RadPow S j (i*d) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      have hr : Rad S (i*d) := ⟨over_mul h.1 i,Nat.mul_pos le h.2⟩
      exact .step hr .zero
    | succ k =>
      have him := ih (by omega) (i := i-1) (by omega)
      have e : i*d=d+(i-1)*d := by rw [Nat.add_comm,← Nat.succ_mul,show (i-1).succ=i by omega]
      rw [e]
      exact .step h him

theorem intrinsic_reverse (he : LeastPos S e) (ar : Arithmetic S e d (q+1))
    (gt : q+1<e) (dp : 0<d) (positive : ∃ x, B S x ∧ 0<x) :
    Principal S e ∧ Surj S e (q+1) := by
  have hq : 1 ≤ q := by
    by_cases hz : q=0
    · have hdiv : ∀ x, S.H x → e ∣ x := by
        intro x hx
        obtain ⟨l,i,hi,ex⟩ := ar_coords ar hx
        rw [hz,Nat.mul_zero] at hi
        rw [ex,show i=0 by omega,Nat.zero_mul,Nat.add_zero]
        exact Nat.dvd_mul_left _ _
      have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right
        (hdiv (S.F+1) (S.conductor _ (by omega)))).mpr
        (hdiv (S.F+2) (S.conductor _ (by omega))))
      omega
    omega
  obtain ⟨hd,hsteps⟩ := ar_steps ar hq (by omega) positive
  have hr : Rad S d := ⟨over_b hd,dp⟩
  constructor
  · intro x hx
    obtain ⟨l,i,hi,ex⟩ := ar_coords ar hx.1
    have hl : 0<l := by
      by_cases hz : l=0
      · subst l; simp at hi; rw [hi] at ex; simp at ex; have := hx.2; omega
      omega
    have e' : (l-1)*e+e=l*e := by rw [← Nat.succ_mul,show (l-1).succ=l by omega]
    exact ⟨_,over_add (over_h (multiples he.1.1 (l-1))) (over_mul hr.1 i),by omega⟩
  intro x hx hn
  obtain ⟨⟨j,t,h,ht,hh,ex⟩,no⟩ := hx
  have pure : ∀ n y, SumB S n y → ∃ i, y=i*d := by
    intro n y hs
    induction hs with
    | nil => exact ⟨0,by simp⟩
    | cons hb _ ih =>
      obtain ⟨i,ei⟩ := hsteps _ hb
      obtain ⟨k,ek⟩ := ih
      exact ⟨i+k,by rw [Nat.add_mul]; omega⟩
  obtain ⟨i,ei⟩ := pure j t ht
  obtain ⟨l,k,_,ek⟩ := ar_coords ar hh
  by_cases hz : l=0
  · rw [hz,Nat.zero_mul] at ek
    have eq : x=e*0+(i+k)*d := by rw [Nat.mul_zero,Nat.add_mul]; omega
    rw [Nat.mul_zero,Nat.zero_add] at eq
    have le : i+k < q+1 := Nat.lt_of_not_ge (fun h => hn (eq.symm ▸ rad_repeat hr (by omega) h))
    rw [eq]
    exact ((ar _).mpr ⟨i+k,le,rfl⟩).1
  have em : (l-1)*e+e=l*e := by rw [← Nat.succ_mul,show (l-1).succ=l by omega]
  exact False.elim (no ⟨_,over_add (over_mul hr.1 (i+k)) (over_h (multiples he.1.1 (l-1))),
    by rw [Nat.add_mul]; omega⟩)

/-- Exponent formulation of the intrinsic criterion in Theorem 8.1. -/
theorem theorem_8_1 (he : LeastPos S e) (hg : Atoms S G) (gt : G.length < e)
    (positive : ∃ x, B S x ∧ 0<x) :
    (Principal S e ∧ Surj S e G.length) ↔ ∃ d, 0<d ∧ Arithmetic S e d G.length := by
  refine ⟨fun h => intrinsic_forward he hg gt h.1 h.2,?_⟩
  rintro ⟨d,dp,ar⟩
  have a : Atom S e := by
    refine ⟨he.1,?_⟩
    intro x y hx hy
    have := he.2 _ hx
    have := hy.2
    omega
  obtain ⟨i,hi,_⟩ := (ar e).mp a
  generalize hv : G.length=v at gt ar hi ⊢
  cases v with
  | zero => omega
  | succ q => exact intrinsic_reverse he ar gt dp positive

end TraceIndex
