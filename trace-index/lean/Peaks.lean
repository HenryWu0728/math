import Minus

namespace TraceIndex
variable {S : Semigroup} {q a b d n l m k i j t x y g P s h : Nat}

/-- P is in the h-th block, s residues use b strictly. -/
structure Cut (q a n d P s h : Nat) : Prop where
  size : a = P+s+1
  pos : 1 ≤ s
  low : h*q < P
  high : P ≤ (h+1)*q
  cmp : h+1+d ≤ (s+1)*n
  next : ¬ Left a q n d (P+1)

theorem cut_exists (r : Minus S q a d b n) (p : Progression S q g a d)
    (off : ¬ InAP a d (q+1) b) (hq : 2 ≤ q) :
    ∃ P s h, 1 ≤ h ∧ Cut q a n d P s h := by
  obtain ⟨P,hP,ha,⟨l,hl,le⟩,hno⟩ := minus_cut r p off hq
  obtain ⟨m,hm,hmn⟩ := least (P := fun z => P ≤ z*q) hl
  have hi := hmn _ hl
  cases m with
  | zero => rw [Nat.zero_mul] at hm; omega
  | succ h =>
    have low : h*q < P := Nat.lt_of_not_ge (fun hh => by have := hmn _ hh; omega)
    have hp : 1 ≤ h := by
      by_cases hz : h=0
      · rw [hz,Nat.one_mul] at hm; omega
      omega
    exact ⟨P,a-(P+1),h,hp,⟨by omega,by omega,low,hm,by rw [show a-(P+1)+1=a-P by omega]; omega,hno⟩⟩

theorem left_of_cut (c : Cut q a n d P s h) : Left a q n d P := by
  have eq := c.size
  exact ⟨h+1,c.high,by rw [show a-P=s+1 by omega]; exact c.cmp⟩

theorem b_side (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (ht : 1 ≤ t) (ts : t ≤ s) : Ap S a (t*b) := by
  have eq := c.size
  apply (pure_b_ap r ht (by omega)).mpr
  intro l hl
  by_cases hh : t*n ≤ l+d
  · exact hh
  exact False.elim (c.next (left_down (i := a-t)
    ⟨l,hl,by rw [show a-(a-t)=t by omega]; omega⟩ (by omega)))

theorem tie_iff (r : Minus S q a d b n) (c : Cut q a n d P s h) :
    Ap S a ((s+1)*b) ↔ h+1+d = (s+1)*n := by
  have eq := c.size
  have lo := c.low
  have hi := c.high
  have le := c.cmp
  rw [pure_b_ap r (by omega) (by omega)]
  constructor
  · intro test
    have := test (h+1) (by omega); omega
  · intro h' l hl
    by_cases hh : l ≤ h
    · have := Nat.mul_le_mul_right q hh; omega
    omega

/-- A mixed representative cannot be maximal at the wrong place. -/
theorem sb_peak (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (strict : h+1+d < (s+1)*n) : MaxAp S a (s*b) := by
  have hs := c.pos
  have ap := b_side r c hs (Nat.le_refl _)
  refine ⟨ap,?_⟩
  intro t ht he
  have extract : ∀ z, M S z → ∃ u v, Atom S u ∧ S.H v ∧ z=u+v := by
    intro z hz
    induction z using Nat.strongRecOn with
    | ind z ih =>
      by_cases sp : ∃ u v, M S u ∧ M S v ∧ z = u+v
      · obtain ⟨u,v,hu,hv,ev⟩ := sp
        have pv := hv.2
        obtain ⟨w,k,hw,hk,ek⟩ := ih u (by omega) hu
        exact ⟨w,k+v,hw,S.add hk hv.1,by omega⟩
      exact ⟨z,0,⟨hz,fun u v hu hv ez => sp ⟨u,v,hu,hv,ez⟩⟩,S.zero,rfl⟩
  obtain ⟨u,v,hu,hv,rfl⟩ := extract t ht
  rw [← Nat.add_assoc] at he
  have ap' := ap_shift he (S.add ap.1 hu.1.1) hv
  rcases (r.layout u).mp hu with ⟨i,hi,rfl⟩ | rfl
  · have hmul : s*b=(s-1)*b+b := by rw [← Nat.succ_mul,show (s-1).succ=s by omega]
    rw [show s*b+(a+i*d) = b+(a+i*d)+(s-1)*b by omega] at ap'
    exact mixed_out r (Nat.le_of_lt_succ hi) (ap_shift ap'
      (S.add r.bMem.1 (((r.layout _).mpr (.inl ⟨i,hi,rfl⟩)).1.1)) (multiples r.bMem.1 _))
  · rw [← Nat.succ_mul] at ap'
    have := (tie_iff r c).mp ap'
    omega

theorem c_peak (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (hi : h*q < i) (top : i ≤ P) : PF S (h*a+i*d) := by
  have size := c.size
  have cmp := c.cmp
  have high := c.high
  have ni := Nat.mul_le_mul_right n (show s+1 ≤ a-i by omega)
  refine ⟨?_,?_⟩
  · rw [minus_membership r (by omega : i<a)]; omega
  intro z hz
  apply by_atoms _ hz
  intro u hu
  rcases (r.layout u).mp hu with ⟨j,hj,rfl⟩ | rfl
  · rw [show h*a+i*d+(a+j*d)=(h+1)*a+(i+j)*d by
      rw [Nat.succ_mul,Nat.add_mul i j]; omega]
    by_cases low : i+j ≤ (h+1)*q
    · exact pure_C r.layout low
    have bound : i+j ≤ (h+2)*q := by rw [Nat.succ_mul (h+1)]; omega
    by_cases ia : i+j < a
    · rw [minus_membership r ia]
      right
      exact Nat.le_of_not_gt (fun bad =>
        c.next (left_down (i := i+j) ⟨h+2,bound,by omega⟩ (by omega)))
    have hh := S.add (pure_C r.layout (i := i+j-a) (l := h+1) (by have hq := Nat.mul_le_mul_right q (show 1 ≤ h+1 by omega); rw [Nat.one_mul] at hq; omega))
      (multiples r.aMem.1 d)
    rw [Nat.mul_comm d a,Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel
      (by omega : a ≤ i+j)] at hh
    exact hh
  · have rel := r.eq
    have hi' : i > 0 := by omega
    have e : i*d=(i-1)*d+d := by rw [← Nat.succ_mul,show (i-1).succ=i by omega]
    rw [show h*a+i*d+u=(h+n)*a+(i-1)*d by rw [Nat.add_mul]; omega]
    have := Nat.mul_le_mul_right q (Nat.add_le_add_left r.pos h)
    exact pure_C r.layout (by omega)


theorem ap_left (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (lo : l*q < i) (hi : i ≤ (l+1)*q) (top : i ≤ P) :
    Ap S a ((l+1)*a+i*d) := by
  have eq := c.size
  have mul := Nat.mul_le_mul_right n (show s+1 ≤ a-i by omega)
  have lh : l ≤ h := by
    by_cases hh : h+1 ≤ l
    · have := Nat.mul_le_mul_right q hh
      have := c.high
      omega
    omega
  have le := c.cmp
  refine ⟨pure_C r.layout hi,?_⟩
  rintro ⟨y,hy,ey⟩
  rw [Nat.succ_mul] at ey
  rw [show y=l*a+i*d by omega,minus_membership r (by omega : i<a)] at hy
  omega

theorem c_only (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (hq : 2 ≤ q) (hf : PF S x) (hi : i<a) (cap' : i ≤ l*q)
    (e : x+a=l*a+i*d) : ∃ j, h*q < j ∧ j ≤ P ∧ x=h*a+j*d := by
  cases l with
  | zero =>
    rw [Nat.zero_mul] at cap'
    have := r.aPos
    rw [show i=0 by omega,Nat.zero_mul,Nat.zero_mul] at e
    omega
  | succ l =>
    rw [Nat.succ_mul] at e
    have ex : x=l*a+i*d := by omega
    have gap := hf.1
    rw [ex,minus_membership r hi] at gap
    have top : i ≤ P := Nat.le_of_not_gt (fun lt =>
      c.next (left_down (i := i) ⟨l+1,cap',by omega⟩ lt))
    have ll : l ≤ h := by
      by_cases hh : h+1 ≤ l
      · have := Nat.mul_le_mul_right q hh
        have := c.high
        omega
      omega
    by_cases eq : l=h
    · subst l; exact ⟨i,by omega,top,ex⟩
    have step := Nat.mul_le_mul_right q (show l+1 ≤ h by omega)
    have low := c.low
    let j := (l+1)*q+1-i
    have jj : j ≤ q := by unfold j; rw [Nat.succ_mul]; omega
    have eqj : i+j=(l+1)*q+1 := by unfold j; omega
    have hh := hf.2 _ (((r.layout _).mpr (.inl ⟨j,by omega,rfl⟩)).1)
    have hap := ap_left r c (l := l+1) (i := i+j) (by omega)
      (by rw [Nat.succ_mul (l+1)]; omega) (by omega)
    exact False.elim (hap.2 ⟨_,hh,by rw [Nat.succ_mul (l+1),Nat.succ_mul l,Nat.add_mul i j]; omega⟩)

/-- Lemma 3.1, stated for maximal Apéry exponents of the form x+a. -/
theorem minus_pf (r : Minus S q a d b n) (c : Cut q a n d P s h)
    (hq : 2 ≤ q) :
    PF S x ↔ (∃ i, h*q < i ∧ i ≤ P ∧ x=h*a+i*d) ∨
      (h+1+d < (s+1)*n ∧ x+a=s*b) := by
  have eq := c.size
  constructor
  · intro hf
    have hmax := (ap_pf r.aMem).mp hf
    rcases ap_pure r hmax.1 with ⟨l,i,hi,hcap,e⟩ | ⟨t,ta,e⟩
    · exact .inl (c_only r c hq hf hi hcap e)
    have pt : 0 < t := by
      by_cases hz : t=0
      · rw [hz,Nat.zero_mul] at e; have := r.aPos; omega
      omega
    have st : s ≤ t := by
      by_cases lt : t<s
      · have h := hmax.2 b r.bMem
        rw [e,← Nat.succ_mul] at h
        exact False.elim (h (b_side r c (by omega) lt))
      omega
    by_cases ts : t=s
    · subst t
      have hh := hmax.2 b r.bMem
      rw [e,← Nat.succ_mul,tie_iff r c] at hh
      have := c.cmp
      exact .inr ⟨by omega,e⟩
    have test := (pure_b_ap r pt (by omega)).mp (e ▸ hmax.1)
    have hi := c.high
    have le := test (h+1) (by omega)
    have cmp := c.cmp
    have hn := r.pos
    have et : t=s+1 := by
      by_cases ht : s+1 < t
      · have := Nat.mul_lt_mul_of_pos_right ht hn; omega
      omega
    subst t
    have bal := minus_balance r (i := P) (by omega)
    rw [show a-P=s+1 by omega,show (s+1)*n=h+1+d by omega,Nat.add_mul (h+1),
      Nat.succ_mul h] at bal
    exact .inl ⟨P,c.low,Nat.le_refl _,by omega⟩
  · rintro (⟨i,hi,top,rfl⟩|⟨lt,ex⟩)
    · exact c_peak r c hi top
    apply (ap_pf r.aMem).mpr
    rw [ex]
    exact sb_peak r c lt

end TraceIndex
