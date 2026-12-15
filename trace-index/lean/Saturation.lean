import Counting
namespace TraceIndex
variable {S : Semigroup} {q g a b d i j k w u x y n p : Nat}

theorem stage_add (hx : Stage S q i x) (hy : S.H y) : Stage S q i (x+y) := by
  obtain ⟨m,t,hm,ht,ex⟩ := hx
  exact ⟨m+y,t,⟨S.add hm.1 hy,fun v hv => by
    rw [Nat.add_right_comm]; exact S.add (hm.2 v hv) hy⟩,ht,by omega⟩

theorem stage_eventual (hc : Covers S q) (hx : Extended S x) :
    ∃ j, Stage S q j x := by
  obtain ⟨m,z,hm,⟨i,t,h,ht,hh,ez⟩,ex⟩ := hx
  obtain ⟨l,s,hl,hs,em⟩ := hc _ hm
  have h0 : Stage S q (q+i) (l+(s+t)) := ⟨_,_,hl,join hs ht,rfl⟩
  rw [show x=l+(s+t)+h by omega]
  exact ⟨_,stage_add h0 hh⟩

theorem stage_full (hc : Covers S q)
    (h : ∀ j x, BasisAt S q j x → Stage S q i x) (hx : Extended S x) : Stage S q i x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hd : Deep S x
    · obtain ⟨m,v,n,t,hm,hv,ht,ex⟩ := hd
      have := hm.2
      have hs := ih (v+t) (by omega) ⟨_,_,hv,⟨n,power_of_sum ht⟩,rfl⟩
      rw [show x=v+t+m by omega]
      exact stage_add hs hm.1
    obtain ⟨j,hj⟩ := stage_eventual hc hx
    exact h j x ⟨hj,hd⟩

theorem Width.large (hw : Width S q a b d w u) (D : Data S q g a d b) : q+1<w := by
  have p := D.progression
  have pop := (first_appearance p.witness p.step p.last (Nat.le_refl (q+1))).mpr (Nat.le_refl _)
  rcases (hw.2 _ _).mp pop with ⟨_,e⟩|⟨⟨j,hj,ej⟩,_⟩
  · have h := ((D.layout b).mpr (.inr rfl)).1.1
    exact False.elim (p.witness.first.1.1 (by rwa [p.last,e]))
  have := Nat.eq_of_mul_eq_mul_right p.pos (Nat.add_left_cancel ej)
  omega

theorem Width.saturated (hw : Width S q a b d w u) (D : Data S q g a d b) :
    (∀ x, Stage S q i x ↔ Extended S x) ↔ w-1≤i := by
  have hq := D.qpos
  have sm := data_simple D
  have gt := hw.large D
  constructor
  · intro he
    have hb := (hw.2 w (a+(w-1)*d)).mpr
      (.inr ⟨⟨w-1,by omega,rfl⟩,hw.1 _ (by omega)⟩)
    have h := (he _).mpr (stage_extended sm (by omega : 1≤q) hb.1)
    rcases (hw.2 i _).mp ⟨h,hb.2⟩ with ⟨_,e⟩|⟨⟨j,hj,ej⟩,_⟩
    · exact False.elim (hw.1 _ (by omega) e)
    have := Nat.eq_of_mul_eq_mul_right D.progression.pos (Nat.add_left_cancel ej)
    omega
  intro hi t
  refine ⟨stage_extended sm (by omega : 1≤q),stage_full (sufficiency hq (data_family D)).index.1 ?_⟩
  intro j x hb
  apply And.left ((hw.2 i x).mpr ?_)
  rcases (hw.2 _ _).mp hb with h|⟨⟨k,hk,ek⟩,ne⟩
  · exact .inl h
  exact .inr ⟨⟨k,by omega,ek⟩,ne⟩

theorem Width.loss (hw : Width S q a b d w u) (D : Data S q g a d b) (hu : u≤1) :
    Count (fun x => Atom S x ∧ Deep S x) (1-u) := by
  have hq := D.qpos
  have sm := data_simple D
  have gt := hw.large D
  have ct := hw.count D.progression.pos hu q
  rw [Nat.min_eq_left (by omega : q+1≤w)] at ct
  have sub : ∀ x, BasisAt S q q x → Atom S x := by
    intro x h
    exact removed (stage_inside sm (by omega : 1≤q) (Nat.le_refl q) h.1) sm (j:=0)
      (by simpa using h.2)
  have eq : (fun x => Atom S x ∧ Deep S x) = (fun x => Atom S x ∧ ¬ BasisAt S q q x) := by
    funext t
    apply propext
    constructor
    · exact fun h => ⟨h.1,fun hb => hb.2 h.2⟩
    rintro ⟨ht,hn⟩
    exact ⟨ht,Classical.byContradiction (fun hh =>
      hn ⟨(sufficiency hq (data_family D)).index.1 t ht.1,hh⟩)⟩
  rw [eq,show 1-u=q+2-(q+1+u) by omega]
  exact count_diff (layout_count D.layout D.progression.pos D.outside) ct sub

end TraceIndex
