import Examples
namespace TraceIndex
variable {x i : Nat}
set_option maxHeartbeats 2000000
namespace RowB10
def mem (x : Nat) := x=0 ∨ (10≤x ∧ x≤12) ∨ (20≤x ∧ x≤24) ∨ (29≤x ∧ x≤36) ∨ 39≤x
def S : Semigroup where
  H := mem
  zero := .inl rfl
  add := by intro x y hx hy; unfold mem at *; omega
  F := 38
  gap := by unfold mem; omega
  conductor := by intro x hx; unfold mem; omega

theorem least_pos : LeastPos S 10 := by
  refine ⟨by change mem 10 ∧ 0<10; unfold mem; omega,?_⟩
  intro x hx
  change mem x ∧ 0<x at hx
  unfold mem at hx
  omega

theorem atoms : Atoms S [10,11,12,29] := by
  refine ⟨by decide,?_⟩
  intro x
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    refine ⟨by change mem x ∧ 0<x; unfold mem; omega,?_⟩
    intro u v hu hv
    change mem u ∧ 0<u at hu
    change mem v ∧ 0<v at hv
    unfold mem at hu hv
    omega
  rintro ⟨hx,ha⟩
  change mem x ∧ 0<x at hx
  have cut : ∀ t, M S t → x>t → ¬mem (x-t) :=
    fun t ht lt hm => ha t (x-t) ht ⟨hm,by omega⟩ (by omega)
  have c10 := cut 10 (by change mem 10 ∧ 0<10; unfold mem; omega)
  have c11 := cut 11 (by change mem 11 ∧ 0<11; unfold mem; omega)
  have c12 := cut 12 (by change mem 12 ∧ 0<12; unfold mem; omega)
  have c29 := cut 29 (by change mem 29 ∧ 0<29; unfold mem; omega)
  unfold mem at hx c10 c11 c12 c29
  omega

theorem pf : PF S x ↔ x=19 ∨ x=37 ∨ x=38 := by
  constructor
  · rintro ⟨hg,h⟩
    change ¬ mem x at hg
    have c10 : mem (x+10) := h 10 (by change mem 10 ∧ 0<10; unfold mem; omega)
    have c11 : mem (x+11) := h 11 (by change mem 11 ∧ 0<11; unfold mem; omega)
    have c12 : mem (x+12) := h 12 (by change mem 12 ∧ 0<12; unfold mem; omega)
    have c29 : mem (x+29) := h 29 (by change mem 29 ∧ 0<29; unfold mem; omega)
    unfold mem at hg c10 c11 c12 c29
    omega
  intro h
  refine ⟨by change ¬ mem x; unfold mem; omega,?_⟩
  intro y hy
  change mem y ∧ 0<y at hy
  change mem (x+y)
  unfold mem at hy ⊢
  omega

theorem offsets : B S x ↔ x=0 ∨ x=1 ∨ x=19 := by
  constructor
  · rintro ⟨f,hf,he⟩
    change f+x=38 at he
    rw [pf] at hf
    omega
  intro h
  exact ⟨38-x,pf.mpr (by omega),by change 38-x+x=38; omega⟩

theorem type_count : Count (B S) 3 :=
  ⟨[0,1,19],by decide,rfl,fun _ => by simp [offsets]⟩

end RowB10

namespace RowC8
def mem (x : Nat) := x=0 ∨ (8≤x ∧ x≤10) ∨ (16≤x ∧ x≤21) ∨ 24≤x
def S : Semigroup where
  H := mem
  zero := .inl rfl
  add := by intro x y hx hy; unfold mem at *; omega
  F := 23
  gap := by unfold mem; omega
  conductor := by intro x hx; unfold mem; omega

theorem least_pos : LeastPos S 8 := by
  refine ⟨by change mem 8 ∧ 0<8; unfold mem; omega,?_⟩
  intro x hx
  change mem x ∧ 0<x at hx
  unfold mem at hx
  omega

theorem atoms : Atoms S [8,9,10,21] := by
  refine ⟨by decide,?_⟩
  intro x
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    refine ⟨by change mem x ∧ 0<x; unfold mem; omega,?_⟩
    intro u v hu hv
    change mem u ∧ 0<u at hu
    change mem v ∧ 0<v at hv
    unfold mem at hu hv
    omega
  rintro ⟨hx,ha⟩
  change mem x ∧ 0<x at hx
  have cut : ∀ t, M S t → x>t → ¬mem (x-t) :=
    fun t ht lt hm => ha t (x-t) ht ⟨hm,by omega⟩ (by omega)
  have c8 := cut 8 (by change mem 8 ∧ 0<8; unfold mem; omega)
  have c9 := cut 9 (by change mem 9 ∧ 0<9; unfold mem; omega)
  have c10 := cut 10 (by change mem 10 ∧ 0<10; unfold mem; omega)
  have c21 := cut 21 (by change mem 21 ∧ 0<21; unfold mem; omega)
  unfold mem at hx c8 c9 c10 c21
  omega

theorem pf : PF S x ↔ x=11 ∨ x=22 ∨ x=23 := by
  constructor
  · rintro ⟨hg,h⟩
    change ¬ mem x at hg
    have c8 : mem (x+8) := h 8 (by change mem 8 ∧ 0<8; unfold mem; omega)
    have c9 : mem (x+9) := h 9 (by change mem 9 ∧ 0<9; unfold mem; omega)
    have c10 : mem (x+10) := h 10 (by change mem 10 ∧ 0<10; unfold mem; omega)
    have c21 : mem (x+21) := h 21 (by change mem 21 ∧ 0<21; unfold mem; omega)
    unfold mem at hg c8 c9 c10 c21
    omega
  intro h
  refine ⟨by change ¬ mem x; unfold mem; omega,?_⟩
  intro y hy
  change mem y ∧ 0<y at hy
  change mem (x+y)
  unfold mem at hy ⊢
  omega

theorem offsets : B S x ↔ x=0 ∨ x=1 ∨ x=12 := by
  constructor
  · rintro ⟨f,hf,he⟩
    change f+x=23 at he
    rw [pf] at hf
    omega
  intro h
  exact ⟨23-x,pf.mpr (by omega),by change 23-x+x=23; omega⟩

theorem type_count : Count (B S) 3 :=
  ⟨[0,1,12],by decide,rfl,fun _ => by simp [offsets]⟩

end RowC8


namespace RowB10
theorem layout : Layout S 2 10 1 29 := by
  intro t
  rw [← atoms.2]
  simp [InAP]
  constructor
  · intro h
    by_cases ht : t=29
    · exact .inr ht
    exact .inl ⟨t-10,by omega,by omega⟩
  rintro (⟨i,hi,he⟩|h) <;> omega

theorem family : Family S 2 10 1 29 :=
  ⟨by decide,by decide,.B (n:=3) (h:=4) (by decide) (by decide) rfl rfl rfl,layout_generates layout⟩

theorem filtration : TraceLaw S 2 10 29 1 10 0 :=
  (corollary_4_4 (by decide) family.positive family.coprime family.generated).2.1
    3 4 (by decide) (by decide) rfl rfl rfl

theorem block : Block S 1 4 20 := by
  constructor
  · intro i hi; change mem (20+i*1) ∧ _; unfold mem; omega
  · intro x hx; change mem x ∧ _ at hx; unfold mem at hx; omega
  intro h; change mem 25 ∧ _ at h; unfold mem at h; omega

theorem fixed : Fixed S 2 10 1 29 3 4 19 :=
  ⟨⟨by decide,by decide,rfl,layout,by decide,by decide⟩,by decide,by decide,by decide,rfl,rfl,rfl,
    fun _ => offsets⟩

theorem powers : FirstStable S 9 ∧ TorsionLaw S 6 := by
  have p := fixed_all fixed (by change mem 20; unfold mem; omega)
    ⟨36,by change mem 36; unfold mem; omega,rfl⟩
  exact ⟨p.1,torsion_fixed_law (by decide) fixed.balance p.2⟩

theorem extra_start : I S 2 10 ∧ B S 19 ∧ 29=10+19 :=
  ⟨least_start least_pos (sufficiency (by decide) family).index (by decide),
    offsets.mpr (by decide),rfl⟩
end RowB10

namespace Example23
theorem layout : Layout E 2 10 1 25 := by
  intro t
  rw [← atoms.2]
  simp [InAP]
  constructor
  · intro h
    by_cases ht : t=25
    · exact .inr ht
    exact .inl ⟨t-10,by omega,by omega⟩
  rintro (⟨i,hi,he⟩|h) <;> omega

theorem family : Family E 2 10 1 25 :=
  ⟨by decide,by decide,.D (p:=2) (L:=1) (by decide) (by decide) rfl rfl,layout_generates layout⟩

theorem filtration : TraceLaw E 2 10 25 1 10 0 :=
  (corollary_4_4 (by decide) family.positive family.coprime family.generated).2.2
    2 (by decide) rfl (.inr ⟨1,by decide,rfl⟩)

theorem block : Block E 1 5 20 := by
  constructor
  · intro i hi; change member (20+i*1) ∧ _; unfold member; omega
  · intro x hx; change member x ∧ _ at hx; unfold member at hx; omega
  intro h; change member 26 ∧ _ at h; unfold member at h; omega

theorem powers : FirstStable E 9 ∧ TorsionLaw E 0 := by
  have plus : Plus E 2 10 1 25 2 := ⟨by decide,by decide,rfl,layout,by decide,by decide⟩
  have all := row_D_powers plus (by decide) (fun _ => steps)
  exact ⟨all.1,torsion_two_law all.2⟩
end Example23

theorem example_4_5 :
    (∀ i, Count (BasisAt RowB10.S 2 i) (min (i+1) 10) ∧
      Count (BasisAt Example23.E 2 i) (min (i+1) 10)) ∧
    (∀ j, j≤4 → ¬T RowB10.S 5 (20+j) ∧ T Example23.E 5 (20+j)) ∧
    FirstStable RowB10.S 9 ∧ FirstStable Example23.E 9 ∧
    TorsionLaw RowB10.S 6 ∧ TorsionLaw Example23.E 0 := by
  refine ⟨fun i => ⟨RowB10.filtration.dim i,Example23.filtration.dim i⟩,?_,
    RowB10.powers.1,Example23.powers.1,RowB10.powers.2,Example23.powers.2⟩
  intro j hj
  rw [← Nat.mul_one j]
  exact ⟨fun h => Nat.not_succ_le_self 4 ((block_iff
    (sufficiency (by decide) RowB10.family).simple (by decide : 1≤5) RowB10.block hj).mp h),
    (block_iff (sufficiency (by decide) Example23.family).simple
      (by decide : 1≤5) Example23.block (by omega : j≤5)).mpr (by decide)⟩
end TraceIndex
