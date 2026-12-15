import Dichotomy

namespace TraceIndex
variable {S : Semigroup} {q a d b n p i j k x y z l m g : Nat}

theorem sub_times (x y z : Nat) : (x-y)*z=x*z-y*z := by
  by_cases h : y ≤ x
  · have eq : (x-y)*z+y*z=x*z := by rw [← Nat.add_mul,Nat.sub_add_cancel h]
    omega
  have := Nat.mul_le_mul_right z (show x ≤ y by omega)
  rw [show x-y=0 by omega,Nat.zero_mul]; omega

theorem dvd_diff {k x y : Nat} (hx : k ∣ x) (hy : k ∣ y) : k ∣ x-y := by
  by_cases h : y ≤ x
  · apply (Nat.dvd_add_iff_left hy).mpr
    rwa [Nat.sub_add_cancel h]
  rw [show x-y=0 by omega]; exact Nat.dvd_zero _

theorem cancel_le {x y k : Nat} (h : x*k ≤ y*k) (hp : 0<k) : x ≤ y :=
  Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right lt hp))

def Ap (S : Semigroup) (a x : Nat) :=
  S.H x ∧ ¬ ∃ y, S.H y ∧ x = y+a

def MaxAp (S : Semigroup) (a x : Nat) :=
  Ap S a x ∧ ∀ t, M S t → ¬ Ap S a (x+t)

theorem ap_pf (ha : M S a) : PF S x ↔ MaxAp S a (x+a) := by
  constructor
  · intro h
    refine ⟨⟨h.2 a ha,?_⟩,?_⟩
    · rintro ⟨y,hy,he⟩
      exact h.1 (by rwa [show x=y by omega])
    intro t ht hp
    exact hp.2 ⟨_,h.2 t ht,by omega⟩
  · intro h
    refine ⟨fun hx => h.1.2 ⟨_,hx,rfl⟩,?_⟩
    intro t ht
    by_cases h' : S.H (x+t)
    · exact h'
    refine False.elim (h.2 t ht ⟨S.add h.1.1 ht.1,?_⟩)
    rintro ⟨y,hy,he⟩
    exact h' (by rwa [show x+t=y by omega])

theorem by_atoms (h : ∀ t, Atom S t → S.H (x+t)) (hy : M S y) : S.H (x+y) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases split : ∃ u v, M S u ∧ M S v ∧ y = u+v
    · obtain ⟨u,v,hu,hv,he⟩ := split
      have hp := hv.2
      rw [he,← Nat.add_assoc]
      exact S.add (ih u (by omega) hu) hv.1
    exact h _ ⟨hy,fun u v hu hv he => split ⟨u,v,hu,hv,he⟩⟩

theorem ap_shift (hx : Ap S a (x+y)) (h1 : S.H x) (h2 : S.H y) : Ap S a x := by
  refine ⟨h1,?_⟩
  rintro ⟨z,hz,he⟩
  exact hx.2 ⟨_,S.add hz h2,by omega⟩

theorem multiples (hx : S.H x) (n : Nat) : S.H (n*x) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact S.zero
  | succ n ih => rw [Nat.succ_mul]; exact S.add ih hx

theorem small_index (co : Nat.gcd a d = 1) (hi : i < a)
    (he : l*a+i*d = m*a+j*d) : i ≤ j := by
  by_cases h : j < i
  · have dv : a ∣ (i-j)*d := by
      have e : (i-j)*d = m*a-l*a := by
        have h' := Nat.mul_le_mul_right d (Nat.le_of_lt h)
        rw [sub_times]; omega
      rw [e]
      exact dvd_diff (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    have dd := Nat.dvd_gcd (Nat.dvd_mul_left a (i-j)) dv
    rw [Nat.gcd_mul_left,co,Nat.mul_one] at dd
    have := Nat.le_of_dvd (show 0 < i-j by omega) dd
    omega
  omega

theorem normal_le (co : Nat.gcd a d = 1) (hi : i < a)
    (he : l*a+i*d = m*a+j*d) : m ≤ l := by
  have h := Nat.mul_le_mul_right d (small_index co hi he)
  exact cancel_le (by omega) (by omega : 0 < a)

theorem ap_atom (p : Progression S q g a d) : M S a :=
  ⟨p.witness.start.1,p.witness.positive⟩

/-- D(i) ≤ l from §3.2 expressed by the inverse staircase. -/
def cap (q p l : Nat) := l*q+l/p

theorem cap_mono (hp : 0 < p) (h : m ≤ l) : cap q p m ≤ cap q p l := by
  have hh : m/p ≤ l/p := (Nat.le_div_iff_mul_le hp).mpr
    (Nat.le_trans ((Nat.le_div_iff_mul_le hp).mp (Nat.le_refl _)) h)
  exact Nat.add_le_add (Nat.mul_le_mul_right q h) hh

theorem cap_period (hp : 0 < p) : cap q p (m+p) = cap q p m + (p*q+1) := by
  unfold cap
  rw [Nat.add_mul,Nat.add_div_right m hp]
  omega

structure Plus (S : Semigroup) (q a d b p : Nat) : Prop where
  pos : 2 ≤ p
  co : Nat.gcd a d = 1
  eq : b = p*a+(p*q+1)*d
  layout : Layout S q a d b
  aPos : 0 < a
  dPos : 0 < d

theorem plus_coords (r : Plus S q a d b p) (hx : S.H x) :
    ∃ l i, i ≤ cap q p l ∧ x = l*a+i*d := by
  have hp := r.pos
  refine induction_atoms (P := fun y => ∃ l i, i ≤ cap q p l ∧ y = l*a+i*d)
    ⟨0,0,Nat.zero_le _,by simp⟩ ?_ ?_ hx
  · intro y hy
    rcases (r.layout y).mp hy with ⟨i,hi,he⟩ | he
    · refine ⟨1,i,?_,by simpa using he⟩
      unfold cap
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_of_lt_succ hi) (Nat.le_add_right _ _)
    exact ⟨p,p*q+1,by unfold cap; rw [Nat.div_self (by omega : 0 < p)]; omega,
      he.trans r.eq⟩
  · rintro y z ⟨l,i,hi,ei⟩ ⟨m,j,hj,ej⟩
    refine ⟨l+m,i+j,?_,by rw [Nat.add_mul,Nat.add_mul i j]; omega⟩
    have hadd : l/p + m/p ≤ (l+m)/p := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
      rw [Nat.add_mul]
      exact Nat.add_le_add ((Nat.le_div_iff_mul_le (by omega : 0 < p)).mp (Nat.le_refl _))
        ((Nat.le_div_iff_mul_le (by omega : 0 < p)).mp (Nat.le_refl _))
    unfold cap at *
    rw [Nat.add_mul]
    omega

theorem plus_realize (r : Plus S q a d b p) (hi : i ≤ cap q p l) :
    S.H (l*a+i*d) := by
  have hp := r.pos
  induction l using Nat.strongRecOn generalizing i with
  | ind l ih =>
    by_cases hz : l=0
    · subst l
      simp [cap] at hi
      simpa [hi] using S.zero
    by_cases h : i ≤ cap q p (l-1)+q
    · let t := min i q
      have ht : t ≤ q := Nat.min_le_right _ _
      have h' : i-t ≤ cap q p (l-1) := by unfold t; omega
      have hx := ih (l-1) (by omega) h'
      have hy := ((r.layout (a+t*d)).mpr (.inl ⟨t,by omega,rfl⟩)).1.1
      have el : l*a = (l-1)*a+a := by rw [← Nat.succ_mul,show (l-1).succ=l by omega]
      have ei : i*d = (i-t)*d+t*d := by
        rw [← Nat.add_mul,show i-t+t=i by unfold t; omega]
      rw [show l*a+i*d=(l-1)*a+(i-t)*d+(a+t*d) by omega]
      exact S.add hx hy
    have hpl : p ≤ l := by
      by_cases hl : l < p
      · unfold cap at hi h
        rw [Nat.div_eq_of_lt hl] at hi
        rw [Nat.div_eq_of_lt (by omega : l-1 < p)] at h
        have he : (l-1)*q+q=l*q := by rw [← Nat.succ_mul,show (l-1).succ=l by omega]
        omega
      omega
    have hcap : cap q p l = cap q p (l-p)+(p*q+1) := by
      rw [← cap_period (by omega : 0 < p),Nat.sub_add_cancel hpl]
    have big : p*q+1 ≤ i := by
      have hmul := Nat.mul_le_mul_right q hpl
      have he : (l-1)*q+q=l*q := by rw [← Nat.succ_mul,show (l-1).succ=l by omega]
      unfold cap at h
      have hn := Nat.le_add_right ((l-1)*q) ((l-1)/p)
      omega
    have hx := ih (l-p) (by omega) (i := i-(p*q+1)) (by omega)
    have hy := ((r.layout b).mpr (.inr rfl)).1.1
    have el : l*a = (l-p)*a+p*a := by rw [← Nat.add_mul,Nat.sub_add_cancel hpl]
    have ei : i*d = (i-(p*q+1))*d+(p*q+1)*d := by
      rw [← Nat.add_mul,Nat.sub_add_cancel big]
    have hb := r.eq
    rw [show l*a+i*d=(l-p)*a+(i-(p*q+1))*d+b by omega]
    exact S.add hx hy

/-- Exact membership at every normalized index, including zero. -/
theorem plus_membership (r : Plus S q a d b p) (hi : i < a) :
    S.H (l*a+i*d) ↔ i ≤ cap q p l := by
  refine ⟨?_,plus_realize r⟩
  intro h
  obtain ⟨m,j,hj,he⟩ := plus_coords r h
  exact Nat.le_trans (small_index r.co hi he)
    (Nat.le_trans hj (cap_mono (Nat.lt_of_lt_of_le (by decide) r.pos) (normal_le r.co hi he)))

theorem plus_wrap (r : Plus S q a d b p) (hi : i ≤ cap q p l + a)
    (ha : a ≤ i) : S.H (l*a+i*d) := by
  have h := plus_realize r (l := l) (i := i-a) (by omega)
  have ma := ((r.layout a).mpr (.inl ⟨0,by omega,by simp⟩)).1.1
  have hh := S.add h (multiples ma d)
  rw [Nat.mul_comm d a, Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel ha] at hh
  exact hh

theorem not_ap_wrap (r : Plus S q a d b p) (hi : i ≤ cap q p l) (ha : a ≤ i) :
    ¬ Ap S a (l*a+i*d) := by
  intro h
  have ha' := ((r.layout a).mpr (.inl ⟨0,by omega,by simp⟩)).1.1
  have ht := plus_realize r (l := l) (i := i-a) (by omega)
  have hd := r.dPos
  have e : i*d = (i-a)*d+((d-1)*a+a) := by
    rw [← Nat.succ_mul,show (d-1).succ=d by omega,Nat.mul_comm d a,
        ← Nat.add_mul,Nat.sub_add_cancel ha]
  exact h.2 ⟨_,S.add ht (multiples ha' (d-1)),by omega⟩


/-- Inverse staircase formulation of Lemma 3.2. The last two
conditions mean that neither b nor a progression atom extends the point. -/
def Peak (q a p l i : Nat) :=
  i < a ∧ cap q p l < i ∧ i ≤ cap q p (l+1) ∧
  a ≤ i+(p*q+1) ∧ min (i+q) (a-1) ≤ cap q p (l+1)

theorem plus_pf (r : Plus S q a d b p) :
    PF S x ↔ ∃ l i, Peak q a p l i ∧ x = l*a+i*d := by
  have hp : 0 < p := Nat.lt_of_lt_of_le (by decide) r.pos
  have ha := ((r.layout a).mpr (.inl ⟨0,by omega,by simp⟩)).1
  constructor
  · intro hf
    obtain ⟨l,i,hi,he⟩ := plus_coords r (hf.2 a ha)
    have ia : i < a := Nat.lt_of_not_ge (fun hh =>
      not_ap_wrap r hi hh (by rw [← he]; exact ((ap_pf ha).mp hf).1))
    cases l with
    | zero =>
      simp [cap] at hi
      rw [hi] at he
      simp at he
      have := r.aPos
      omega
    | succ l =>
      rw [Nat.succ_mul] at he
      have ex : x=l*a+i*d := by omega
      have lo : cap q p l < i := Nat.lt_of_not_ge (fun h =>
        hf.1 (by rw [ex]; exact plus_realize r h))
      refine ⟨l,i,⟨ia,lo,hi,?_,?_⟩,ex⟩
      · by_cases h : i+(p*q+1) < a
        · have hh := hf.2 b (((r.layout b).mpr (.inr rfl)).1)
          have e : x+b=(l+p)*a+(i+(p*q+1))*d := by
            rw [ex,r.eq,Nat.add_mul l p,Nat.add_mul i]; omega
          rw [e,plus_membership r h,cap_period hp] at hh
          omega
        omega
      · let t := min (i+q) (a-1)-i
        have ht : t ≤ q := by unfold t; omega
        have it : i+t < a := by unfold t; omega
        have hh := hf.2 (a+t*d) (((r.layout _).mpr (.inl ⟨t,by omega,rfl⟩)).1)
        have e : x+(a+t*d)=(l+1)*a+(i+t)*d := by
          rw [ex,Nat.succ_mul,Nat.add_mul i]; omega
        rw [e,plus_membership r it] at hh
        have : min (i+q) (a-1)=i+t := by unfold t; omega
        rwa [this]
  · rintro ⟨l,i,⟨ia,lo,_,near,flat⟩,rfl⟩
    refine ⟨fun h => Nat.not_le_of_gt lo ((plus_membership r ia).mp h),?_⟩
    intro y hy
    apply by_atoms _ hy
    intro z hz
    rcases (r.layout z).mp hz with ⟨j,hj,rfl⟩ | rfl
    · rw [show l*a+i*d+(a+j*d)=(l+1)*a+(i+j)*d by
            rw [Nat.succ_mul,Nat.add_mul i]; omega]
      by_cases h : i+j < a
      · exact plus_realize r (by omega)
      have hq : q ≤ cap q p (l+1) := by
        unfold cap
        rw [Nat.succ_mul]
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      exact plus_wrap r (by omega) (by omega)
    · rw [r.eq,show l*a+i*d+(p*a+(p*q+1)*d)=(l+p)*a+(i+(p*q+1))*d by
            rw [Nat.add_mul l p,Nat.add_mul i]; omega]
      apply plus_wrap r _ near
      rw [cap_period hp]; omega

end TraceIndex
