import FiberLaw
namespace TraceIndex
variable {S : Semigroup} {q a b d n p g h e t i j x y z w r : Nat}

theorem stage_from_power (start : I S q a) (hx : Power S i x) :
    Stage S q i (a+x) := by
  obtain ⟨u,v,hu,hv,ex⟩ := hx
  rw [show a+x=a+u+v by omega]
  exact stage_add ⟨a,u,start,hu,rfl⟩ hv

theorem shift_basis (tr : Translate S q a) (start : I S q a) :
    BasisAt S q i (a+x) ↔ (Power S i x ∧ ¬ Extended S x) ∨
      (BasisAt S q i (a+x) ∧ ¬ Power S i x) := by
  constructor
  · intro hb
    by_cases hp : Power S i x
    · exact .inl ⟨hp,fun h => hb.2 ((translate_deep tr).mpr h)⟩
    exact .inr ⟨hb,hp⟩
  rintro (⟨hp,hn⟩|⟨h,_⟩)
  · exact ⟨stage_from_power start hp,fun h => hn ((translate_deep tr).mp h)⟩
  exact h

theorem survives_minimal (hp : Power S i x) (hx : ¬ Extended S x) : Minimal S i x := by
  refine ⟨hp,?_⟩
  rintro ⟨u,v,hu,hv,eq⟩
  exact hx ⟨v,u,hv,⟨_,hu⟩,by omega⟩

theorem type_three_lift (D : Data S q g a d b) (r : Row3 q a d b) (hi : 1≤i)
    (hb : BasisAt S q i y) : ∃ x, Power S i x ∧ y=a+x := by
  have sm := data_simple D
  have hq := D.qpos
  have p := D.progression
  have point : ∀ j, j≤i → y=a+j*d → ∃ x, Power S i x ∧ y=a+x :=
    fun _ hj he => ⟨_,line_power p.step hj,he⟩
  cases D.table with
  | A _ hh hs eb he ea _ => exact False.elim (r.not_A hq D.co hh hs eb he ea)
  | D hp hl eb ea _ => exact False.elim (r.not_D hq D.co hp hl eb ea)
  | @B' n h z hn _ eb _ _ ez ht =>
    have m : Minus S q a d b n := ⟨by omega,D.co,eb,D.layout,p.witness.positive,p.pos⟩
    rcases (basis_shape D (exception_minus m hn hq sm)).mp hb with ⟨ey,_⟩|⟨j,hj,ej,_⟩
    · exact ⟨z,power_of_sum (pad (.cons ((ht _).mpr (.inr (.inr rfl))) .nil) hi),by omega⟩
    exact point j hj ej
  | @C k hp eb _ _ =>
    rcases ((plus_filtration D hp eb).2 i y).mp hb with ⟨bad,_⟩|⟨⟨j,hj,ej⟩,_⟩
    · omega
    exact point j (by omega) ej

theorem basis_exact (hq : 2≤q) (h : Classified3 S q) (he : LeastPos S e) (hi : 1≤i) :
    BasisAt S q i y ↔ ∃ x, Minimal S i x ∧ ¬ TorsionExp S i x ∧ y=e+x := by
  obtain ⟨a,d,b,f,r,inv⟩ := classified_form hq h
  have eq := Nat.le_antisymm (he.2 _ inv.1.1) (inv.1.2 _ he.1)
  subst e
  obtain ⟨g,D⟩ := obtain_data hq f
  have tr := translate_three hq h inv.1
  constructor
  · intro hb
    obtain ⟨x,hx,rfl⟩ := type_three_lift D r hi hb
    have hn : ¬ Extended S x := fun hh => hb.2 ((translate_deep tr).mpr hh)
    exact ⟨_,survives_minimal hx hn,fun ht => hn (torsion_iff.mp ht).2,rfl⟩
  rintro ⟨x,hx,hn,rfl⟩
  exact ⟨stage_from_power D.progression.witness.start hx.1,
    fun hd => hn (torsion_iff.mpr ⟨hx,(translate_deep tr).mp hd⟩)⟩

theorem no_loss_iff (tr : Translate S q e) :
    (∀ x, Atom S x → ¬ Deep S x) ↔ ∀ x, ¬ TorsionExp S q x := by
  constructor
  · intro h x ht
    have k := (kernel_q tr).mpr ht
    exact h _ k.1 k.2
  intro h x hx hd
  obtain ⟨y,_,rfl⟩ := (translate_atoms tr).mp hx
  exact h y ((kernel_q tr).mp ⟨hx,hd⟩)

theorem TorsionLaw.detect (law : TorsionLaw S t) (hq : 2≤q) (cut : t=0 ∨ q≤t) :
    (∀ x, ¬ TorsionExp S q x) ↔ t=0 := by
  constructor
  · intro hn
    rcases cut with h|h
    · exact h
    obtain ⟨A,_,ea,ma⟩ := law q
    rw [if_pos (by omega : 1≤q ∧ q≤t)] at ea
    cases A with
    | nil => rw [List.length_nil] at ea; omega
    | cons x l => exact False.elim (hn x ((ma _).mp (.head _)))
  exact fun hz => (law.free.mpr hz) q

theorem fiber_parameters (hq : 2≤q) (f : Family S q a d b) (r : Row3 q a d b) :
    ∃ t, TorsionLaw S t ∧ (t=0 ∨ q≤t) ∧ (t=0 ↔ FirstStable S (a-2)) := by
  have v := sufficiency hq f
  have pa := ((v.layout a).mpr (.inl ⟨0,by omega,by simp⟩)).1.2
  cases theorem_5_1 hq f with
  | rowA _ hh hs eb he ea _ _ => exact False.elim (r.not_A hq f.coprime hh hs eb he ea)
  | rowD hp hl eb ea _ _ => exact False.elim (r.not_D hq f.coprime hp hl eb ea)
  | @rowB n h z hn hh eb he ea ez ht pow =>
    have F : Fixed S q a d b n h z :=
      ⟨⟨by omega,f.coprime,eb,v.layout,pa,f.positive⟩,hq,hn,hh,ea,he,ez,ht⟩
    have le := Nat.mul_le_mul_right q (show 1≤n-1 by omega)
    rw [Nat.one_mul] at le
    refine ⟨_,torsion_fixed_law pa F.balance pow.2,by split <;> omega,?_⟩
    have hs := pow.1
    unfold fixedRho at hs
    split
    · next hle => rw [if_pos hle] at hs; exact ⟨fun _ => hs,fun _ => rfl⟩
    next hgt =>
      rw [if_neg hgt] at hs
      exact ⟨fun h => False.elim (by omega),fun h => by have := stable_unique hs h; omega⟩
  | @rowC k hp eb ea ht pow =>
    have le := Nat.mul_le_mul_right q (show 1≤k-1 by omega)
    rw [Nat.one_mul] at le
    have dz : 2*d<extra (k-1) q a d := by
      unfold extra
      have := Nat.mul_pos (show 0<k-1 by omega) pa
      have := Nat.mul_le_mul_right d (show 2≤(k-1)*q+2 by omega)
      omega
    refine ⟨_,torsion_moving_law f.positive dz pow.2,.inr (by omega),?_⟩
    exact ⟨fun h => False.elim (by omega),fun h => by have := stable_unique pow.1 h; omega⟩

theorem fiber_equivalences (hq : 2≤q) (h : Classified3 S q) (he : LeastPos S e) :
    ((∀ i x, ¬ TorsionExp S i x) ↔ ∀ x, Atom S x → ¬ Deep S x) ∧
    ((∀ x, Atom S x → ¬ Deep S x) ↔ FirstStable S (e-2)) := by
  obtain ⟨a,d,b,f,r,inv⟩ := classified_form hq h
  obtain ⟨t,law,cut,st⟩ := fiber_parameters hq f r
  have eq := Nat.le_antisymm (he.2 _ inv.1.1) (inv.1.2 _ he.1)
  subst a
  have h0 := (no_loss_iff (translate_three hq h he)).trans (law.detect hq cut)
  exact ⟨law.free.trans h0.symm,h0.trans st⟩
end TraceIndex
