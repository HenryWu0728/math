import Boundary
namespace TraceIndex
variable {S : Semigroup} {e q x y z a d f i j t u n : Nat}

theorem canonical_dual : Power S 1 x ↔ ¬ ∃ y, S.H y ∧ x+y=S.F := by
  constructor
  · rintro ⟨t,h,ht,hh,ex⟩ ⟨z,hz,ez⟩
    cases ht with
    | cons hb h0 =>
      cases h0
      obtain ⟨u,hu,eu⟩ := hb
      exact hu.1 (by rw [show u=h+z by omega]; exact S.add hh hz)
  intro no
  by_cases lt : S.F<x
  · exact ⟨0,x,pad .nil (by omega),S.conductor _ lt,by omega⟩
  have gap : ¬ S.H (S.F-x) := fun h => no ⟨_,h,by omega⟩
  obtain ⟨h,hh,hf⟩ := pf_extend gap
  have le := pf_le hf
  have hb : B S (x-h) := ⟨_,hf,by omega⟩
  exact ⟨x-h,h,.cons hb .nil,hh,by omega⟩

def Extended (S : Semigroup) (x : Nat) :=
  ∃ y z, M S y ∧ Over S z ∧ x=y+z

theorem Edge.extended (E : Edge S q e f d) :
    Extended S x ↔ M S x ∨ x=f ∨ x=S.F := by
  obtain ⟨w,hw,ew⟩ := E.diff
  have last := E.last
  constructor
  · rintro ⟨y,z,hy,⟨k,t,l,ht,hl,ez⟩,ex⟩
    suffices ∀ n u, SumB S n u → ∀ v, M S v → M S (v+u) ∨ v+u=f ∨ v+u=S.F by
      have hp := hy.2
      rw [show x=y+l+t by omega]
      exact this _ _ ht (y+l) ⟨S.add hy.1 hl,by omega⟩
    intro n u hu
    induction hu with
    | nil => exact fun _ hm => .inl hm
    | @cons n t c hc _ ih =>
      intro v hv
      have vp := hv.2
      rcases ih v hv with hm|hf|hF
      · rcases E.shift hm hc with h1|h1
        · exact .inl (by rw [show v+(c+t)=v+t+c by omega]; exact h1)
        exact .inr (.inl (by omega))
      · by_cases h : c=d
        · exact .inr (.inr (by omega))
        have hx := E.ordinary hc h w hw
        rcases E.shift hx E.step with h1|h1
        · exact .inl (by rw [show v+(c+t)=w+c+d by omega]; exact h1)
        exact .inr (.inl (by omega))
      by_cases hz : c=0
      · exact .inr (.inr (by omega))
      exact .inl ⟨S.conductor _ (by omega),by omega⟩
  rintro (hm|hx|hx)
  · exact ⟨x,0,hm,over_h S.zero,rfl⟩
  · exact ⟨_,_,hw,over_b E.step,by omega⟩
  exact ⟨_,_,hw,over_add (over_b E.step) (over_b E.step),by omega⟩

theorem Edge.no_B (E : Edge S q e f d) (hb : B S x) : ¬ Extended S x := by
  intro ex
  rcases E.extended.mp ex with hm|hf|hF
  · exact step_gap S hb hm.2 hm.1
  · obtain ⟨z,hz,ez⟩ := hb
    have last := E.last
    have he : z=d := by omega
    obtain ⟨w,hw,ew⟩ := E.diff
    exact E.pf.1 (by rw [show f=z+w by omega]; exact hz.2 w hw)
  obtain ⟨z,hz,ez⟩ := hb
  exact hz.1 (by rw [show z=0 by omega]; exact S.zero)

theorem Edge.socle_pair (E : Edge S q e f d) (hx : B S x) (ne : x≠d)
    (hy : B S y) : Power S 1 (x+y) ∨ x+y=S.F := by
  by_cases eq : x+y=S.F
  · exact .inr eq
  left
  apply canonical_dual.mpr
  rintro ⟨t,ht,he⟩
  obtain ⟨z,hz,ez⟩ := hx
  have ht' : M S t := ⟨ht,by omega⟩
  have e1 : z=t+y := by omega
  have esc : Escape S z := ⟨hz.1,t,y,ht',hy,e1⟩
  have := E.unique _ esc
  have := E.last
  omega

def Pure (S : Semigroup) (d n x : Nat) :=
  ∃ i h, i ≤ n ∧ S.H h ∧ x=i*d+h

theorem Edge.decompose (E : Edge S q e f d) (hj : 1≤j) :
    Power S j x ↔ Power S 1 x ∨ Pure S d j x := by
  constructor
  · rintro ⟨t,h,ht,hh,he⟩
    suffices ∀ n u, SumB S n u → Power S 1 u ∨ Pure S d n u by
      rcases this _ _ ht with h1|⟨i,l,hi,hl,el⟩
      · rw [he]; exact .inl (power_add h1 hh)
      exact .inr ⟨i,_,hi,S.add hl hh,by omega⟩
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hu
      by_cases h : u=n*d
      · exact .inr ⟨n,0,Nat.le_refl _,S.zero,h⟩
      have exp : ∀ m v, SumB S m v → v≠m*d →
          ∃ k c s, m=k+1 ∧ B S c ∧ c≠d ∧ SumB S k s ∧ v=c+s := by
        intro m v hv
        induction hv with
        | nil => simp
        | @cons k s c hc hs ih' =>
          intro neq
          by_cases ne : c=d
          · subst c
            rw [Nat.succ_mul] at neq
            obtain ⟨l,b,t,hl,hb,nb,ht,et⟩ := ih' (by omega)
            exact ⟨l+1,b,d+t,by omega,hb,nb,.cons hc ht,by omega⟩
          exact ⟨k,c,s,rfl,hc,ne,hs,rfl⟩
      obtain ⟨k,c,s,eq,hc,nc,hs,es⟩ := exp n u hu h
      cases hs with
      | nil => rw [es]; exact .inl (power_of_sum (.cons hc .nil))
      | @cons l t b hb ht =>
        rcases E.socle_pair hc nc hb with ⟨v,m,hv,hm,ev⟩|ef
        · rcases ih (l+1) (by omega) (v+t) (by
            cases hv with
            | cons hz h0 => cases h0; exact .cons hz ht) with h1|⟨i,h',hi,hh',ee⟩
          · rw [show u=v+t+m by omega]; exact .inl (power_add h1 hm)
          exact .inr ⟨i,_,by omega,S.add hh' hm,by omega⟩
        obtain ⟨w,hw,ew⟩ := E.diff
        have last := E.last
        by_cases hz : t=0
        · exact .inr ⟨2,w,by omega,hw.1,by rw [Nat.two_mul]; omega⟩
        have gt : S.F<u := by omega
        exact .inl ⟨0,u,pad .nil (by omega),S.conductor _ gt,by omega⟩
  rintro (h|⟨i,t,hi,ht,rfl⟩)
  · exact power_mono hj h
  exact power_add (line_power E.step hi) ht

theorem Edge.high (E : Edge S q e f d) : Power S 1 ((q+3)*d) := by
  obtain ⟨a,ha,ef⟩ := E.finite_block
  have last := E.last
  apply canonical_dual.mpr
  rintro ⟨y,hy,ey⟩
  rw [Nat.succ_mul (q+2),Nat.succ_mul (q+1)] at ey
  have eq : a=y+d := by omega
  have ma : M S a := by simpa using ha.run 0 (by omega)
  by_cases hz : y=0
  · exact step_gap S E.step E.dp (by rw [show d=a by omega]; exact ma.1)
  exact ha.before y ⟨hy,by omega⟩ eq

theorem Edge.over_power (E : Edge S q e f d) (hx : Over S x) : Power S (q+2) x := by
  have step : ∀ z, Power S (q+3) z → Power S (q+2) z := by
    intro z hz
    rcases (E.decompose (by omega : 1≤q+3)).mp hz with h|⟨i,t,hi,ht,rfl⟩
    · exact power_mono (by omega) h
    by_cases le : i≤q+2
    · exact power_add (line_power E.step le) ht
    rw [show i=q+3 by omega]
    exact power_add (power_mono (by omega) E.high) ht
  obtain ⟨k,t,h,ht,hh,rfl⟩ := hx
  apply power_add _ hh
  induction ht with
  | nil => exact power_zero S _
  | cons hb _ ih =>
    apply step
    rw [show q+3=1+(q+2) by omega]
    exact power_product (power_of_sum (.cons hb .nil)) ih

theorem Edge.base_iff (E : Edge S q e f d) (hj : 1 ≤ j) :
    Minimal S j x ↔ Power S j x ∧ ¬ Extended S x := by
  constructor
  · rintro ⟨hx,hn⟩
    refine ⟨hx,?_⟩
    intro h
    obtain ⟨w,hw,ew⟩ := E.diff
    rcases E.extended.mp h with hm|ef|eF
    · exact hn ⟨0,x,power_zero S j,hm,by omega⟩
    · exact hn ⟨d,w,power_of_sum (pad (.cons E.step .nil) hj),hw,by omega⟩
    by_cases le : 2≤j
    · have := E.last
      exact hn ⟨_,w,line_power E.step le,hw,by rw [Nat.two_mul]; omega⟩
    rw [show j=1 by omega] at hx
    exact canonical_dual.mp hx ⟨0,S.zero,by omega⟩
  rintro ⟨hx,hn⟩
  exact ⟨hx,fun ⟨u,v,hu,hv,he⟩ => hn ⟨v,u,hv,⟨_,hu⟩,by omega⟩⟩

theorem Edge.new_point (E : Edge S q e f d) (lo : 2≤i) (hi : i≤q+2) :
    ¬ Power S 1 (i*d) ∧ ¬ Extended S (i*d) := by
  obtain ⟨a,ha,ef⟩ := E.finite_block
  have last := E.last
  have ht := ha.run (q+2-i) (by omega)
  have mt := ht.2
  have em : i*d+(q+2-i)*d=(q+1)*d+d := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hi,Nat.succ_mul (q+1)]
  have notK : ¬ Power S 1 (i*d) := fun h => canonical_dual.mp h ⟨_,ht.1,by omega⟩
  refine ⟨notK,?_⟩
  intro h
  rcases E.extended.mp h with hm|eq|eq
  · exact notK ⟨0,_,pad .nil (by omega),hm.1,by omega⟩
  · obtain ⟨w,hw,ew⟩ := E.diff
    exact notK ⟨d,w,.cons E.step .nil,hw.1,by omega⟩
  omega

theorem Edge.generators (E : Edge S q e f d) (hj : 1≤j) :
    Minimal S j x ↔ B S x ∨ ∃ i, 2≤i ∧ i≤min j (q+2) ∧ x=i*d := by
  rw [E.base_iff hj]
  constructor
  · rintro ⟨hx,hn⟩
    have h' : Power S (min j (q+2)) x := by
      by_cases le : j≤q+2
      · rwa [Nat.min_eq_left le]
      rw [Nat.min_eq_right (by omega : q+2 ≤ j)]
      exact E.over_power ⟨_,hx⟩
    rcases (E.decompose (by omega : 1 ≤ min j (q+2))).mp h' with
      ⟨t,k,ht,hk,eq⟩ | ⟨i,k,hi,hk,eq⟩
    · by_cases hz : k=0
      · cases ht with
        | cons hb hz' =>
          cases hz'
          simp only [hz,Nat.add_zero] at eq
          exact .inl (eq.symm ▸ hb)
      exact False.elim (hn ⟨k,t,⟨hk,by omega⟩,⟨_,power_of_sum ht⟩,by omega⟩)
    by_cases hz : k=0
    · rw [hz,Nat.add_zero] at eq
      by_cases lo : 2≤i
      · exact .inr ⟨_,lo,hi,eq⟩
      by_cases h0 : i=0
      · rw [eq,h0,Nat.zero_mul]; exact .inl (zero_B S)
      rw [eq,show i=1 by omega,Nat.one_mul]
      exact .inl E.step
    exact False.elim (hn ⟨k,_,⟨hk,by omega⟩,over_mul (over_b E.step) i,by omega⟩)
  rintro (hb | ⟨i,lo,hi,rfl⟩)
  · exact ⟨power_of_sum (pad (.cons hb .nil) hj),E.no_B hb⟩
  exact ⟨line_power E.step (by omega),(E.new_point lo (by omega)).2⟩

theorem Edge.stable (E : Edge S q e f d) : FirstStable S (q+2) := by
  apply stable_test (z := (q+2)*d)
  · exact fun _ _ _ h => E.over_power ⟨_,h.1⟩
  · exact (E.generators (by omega)).mpr (.inr ⟨q+2,by omega,by omega,rfl⟩)
  intro h
  rcases (E.generators (by omega : 1≤q+2-1)).mp h with hb|⟨i,_,hi,he⟩
  · exact (E.new_point (i:=q+2) (by omega) (by omega)).1 (power_of_sum (.cons hb .nil))
  have := Nat.eq_of_mul_eq_mul_right E.dp he
  omega

end TraceIndex
