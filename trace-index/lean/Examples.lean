import Sharp
namespace TraceIndex
variable {x y t i n : Nat}
set_option maxHeartbeats 2000000
namespace Eight
def mem (x : Nat) := x=0 ∨ (8≤x ∧ x≤12) ∨ 16≤x
def S : Semigroup where
  H := mem
  zero := .inl rfl
  add := by intro x y hx hy; unfold mem at *; omega
  F := 15
  gap := by unfold mem; omega
  conductor := by intro x hx; unfold mem; omega

theorem least_pos : LeastPos S 8 := by
  refine ⟨by change mem 8 ∧ 0<8; unfold mem; omega,?_⟩
  intro x hx
  change mem x ∧ 0<x at hx
  unfold mem at hx
  omega

theorem atoms : Atoms S [8,9,10,11,12] := by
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
  have c11 := cut 11 (by change mem 11 ∧ 0<11; unfold mem; omega)
  have c12 := cut 12 (by change mem 12 ∧ 0<12; unfold mem; omega)
  unfold mem at hx c8 c9 c10 c11 c12
  omega

theorem pf : PF S x ↔ x=13 ∨ x=14 ∨ x=15 := by
  constructor
  · rintro ⟨hg,h⟩
    change ¬ mem x at hg
    have c8 : mem (x+8) := h 8 (by change mem 8 ∧ 0<8; unfold mem; omega)
    have c9 : mem (x+9) := h 9 (by change mem 9 ∧ 0<9; unfold mem; omega)
    have c10 : mem (x+10) := h 10 (by change mem 10 ∧ 0<10; unfold mem; omega)
    have c11 : mem (x+11) := h 11 (by change mem 11 ∧ 0<11; unfold mem; omega)
    have c12 : mem (x+12) := h 12 (by change mem 12 ∧ 0<12; unfold mem; omega)
    unfold mem at hg c8 c9 c10 c11 c12
    omega
  intro h
  refine ⟨by change ¬ mem x; unfold mem; omega,?_⟩
  intro y hy
  change mem y ∧ 0<y at hy
  change mem (x+y)
  unfold mem at hy ⊢
  omega

theorem offsets : B S x ↔ x=0 ∨ x=1 ∨ x=2 := by
  constructor
  · rintro ⟨f,hf,he⟩
    change f+x=15 at he
    rw [pf] at hf
    omega
  intro h
  exact ⟨15-x,pf.mpr (by omega),by change 15-x+x=15; omega⟩

theorem type_count : Count (B S) 3 :=
  ⟨[0,1,2],by decide,rfl,fun _ => by simp [offsets]⟩

end Eight

namespace Seventeen
def mem (x : Nat) := x=0 ∨ (17≤x ∧ x≤19) ∨ (22≤x ∧ x≤24) ∨ (34≤x ∧ x≤48) ∨ 51≤x
def S : Semigroup where
  H := mem
  zero := .inl rfl
  add := by intro x y hx hy; unfold mem at *; omega
  F := 50
  gap := by unfold mem; omega
  conductor := by intro x hx; unfold mem; omega

theorem least_pos : LeastPos S 17 := by
  refine ⟨by change mem 17 ∧ 0<17; unfold mem; omega,?_⟩
  intro x hx
  change mem x ∧ 0<x at hx
  unfold mem at hx
  omega

theorem atoms : Atoms S [17,18,19,22,23,24] := by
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
  have c17 := cut 17 (by change mem 17 ∧ 0<17; unfold mem; omega)
  have c18 := cut 18 (by change mem 18 ∧ 0<18; unfold mem; omega)
  have c19 := cut 19 (by change mem 19 ∧ 0<19; unfold mem; omega)
  have c22 := cut 22 (by change mem 22 ∧ 0<22; unfold mem; omega)
  have c23 := cut 23 (by change mem 23 ∧ 0<23; unfold mem; omega)
  have c24 := cut 24 (by change mem 24 ∧ 0<24; unfold mem; omega)
  unfold mem at hx c17 c18 c19 c22 c23 c24
  omega

theorem pf : PF S x ↔ x=20 ∨ x=21 ∨ x=29 ∨ x=49 ∨ x=50 := by
  constructor
  · rintro ⟨hg,h⟩
    change ¬ mem x at hg
    have c17 : mem (x+17) := h 17 (by change mem 17 ∧ 0<17; unfold mem; omega)
    have c18 : mem (x+18) := h 18 (by change mem 18 ∧ 0<18; unfold mem; omega)
    have c19 : mem (x+19) := h 19 (by change mem 19 ∧ 0<19; unfold mem; omega)
    have c22 : mem (x+22) := h 22 (by change mem 22 ∧ 0<22; unfold mem; omega)
    have c23 : mem (x+23) := h 23 (by change mem 23 ∧ 0<23; unfold mem; omega)
    have c24 : mem (x+24) := h 24 (by change mem 24 ∧ 0<24; unfold mem; omega)
    unfold mem at hg c17 c18 c19 c22 c23 c24
    omega
  intro h
  refine ⟨by change ¬ mem x; unfold mem; omega,?_⟩
  intro y hy
  change mem y ∧ 0<y at hy
  change mem (x+y)
  unfold mem at hy ⊢
  omega

theorem offsets : B S x ↔ x=0 ∨ x=1 ∨ x=21 ∨ x=29 ∨ x=30 := by
  constructor
  · rintro ⟨f,hf,he⟩
    change f+x=50 at he
    rw [pf] at hf
    omega
  intro h
  exact ⟨50-x,pf.mpr (by omega),by change 50-x+x=50; omega⟩

theorem type_count : Count (B S) 5 :=
  ⟨[0,1,21,29,30],by decide,rfl,fun _ => by simp [offsets]⟩

end Seventeen

namespace Four
def mem (x : Nat) := x=0 ∨ x=4 ∨ 6≤x
def S : Semigroup where
  H := mem
  zero := .inl rfl
  add := by intro x y hx hy; unfold mem at *; omega
  F := 5
  gap := by unfold mem; omega
  conductor := by intro x hx; unfold mem; omega

theorem least_pos : LeastPos S 4 := by
  refine ⟨by change mem 4 ∧ 0<4; unfold mem; omega,?_⟩
  intro x hx
  change mem x ∧ 0<x at hx
  unfold mem at hx
  omega

theorem atoms : Atoms S [4,6,7,9] := by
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
  have c4 := cut 4 (by change mem 4 ∧ 0<4; unfold mem; omega)
  have c6 := cut 6 (by change mem 6 ∧ 0<6; unfold mem; omega)
  have c7 := cut 7 (by change mem 7 ∧ 0<7; unfold mem; omega)
  have c9 := cut 9 (by change mem 9 ∧ 0<9; unfold mem; omega)
  unfold mem at hx c4 c6 c7 c9
  omega

theorem pf : PF S x ↔ x=2 ∨ x=3 ∨ x=5 := by
  constructor
  · rintro ⟨hg,h⟩
    change ¬ mem x at hg
    have c4 : mem (x+4) := h 4 (by change mem 4 ∧ 0<4; unfold mem; omega)
    have c6 : mem (x+6) := h 6 (by change mem 6 ∧ 0<6; unfold mem; omega)
    have c7 : mem (x+7) := h 7 (by change mem 7 ∧ 0<7; unfold mem; omega)
    have c9 : mem (x+9) := h 9 (by change mem 9 ∧ 0<9; unfold mem; omega)
    unfold mem at hg c4 c6 c7 c9
    omega
  intro h
  refine ⟨by change ¬ mem x; unfold mem; omega,?_⟩
  intro y hy
  change mem y ∧ 0<y at hy
  change mem (x+y)
  unfold mem at hy ⊢
  omega

theorem offsets : B S x ↔ x=0 ∨ x=2 ∨ x=3 := by
  constructor
  · rintro ⟨f,hf,he⟩
    change f+x=5 at he
    rw [pf] at hf
    omega
  intro h
  exact ⟨5-x,pf.mpr (by omega),by change 5-x+x=5; omega⟩

theorem type_count : Count (B S) 3 :=
  ⟨[0,2,3],by decide,rfl,fun _ => by simp [offsets]⟩

end Four


theorem sum_two_iff {S : Semigroup} :
    SumB S 2 x ↔ ∃ a b, B S a ∧ B S b ∧ x=a+b := by
  constructor
  · intro h
    cases h with
    | cons ha hs =>
      cases hs with
      | cons hb ht =>
        cases ht
        exact ⟨_,_,ha,hb,rfl⟩
  rintro ⟨a,b,ha,hb,rfl⟩
  exact .cons ha (.cons hb .nil)

namespace Eight
theorem sums : SumB S 2 x ↔ x≤4 := by
  rw [sum_two_iff]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    rw [offsets] at ha hb; omega
  intro h
  exact ⟨min x 2,x-min x 2,offsets.mpr (by omega),offsets.mpr (by omega),by omega⟩

theorem translate : Translate S 2 8 := by
  intro t
  constructor
  · intro ht
    change mem t ∧ 0<t at ht
    unfold mem at ht
    by_cases low : t≤12
    · exact ⟨t-8,power_of_sum (sums.mpr (by omega)),by omega⟩
    by_cases mid : t<24
    · refine ⟨t-8,⟨min (t-16) 4,t-8-min (t-16) 4,sums.mpr (by omega),?_,by omega⟩,by omega⟩
      change mem _
      unfold mem; omega
    exact ⟨t-8,⟨0,t-8,sums.mpr (by omega),by change mem _; unfold mem; omega,by omega⟩,by omega⟩
  rintro ⟨y,⟨i,u,hi,hu,ey⟩,ee⟩
  change mem u at hu
  change mem t ∧ 0<t
  rw [sums] at hi
  unfold mem at hu ⊢
  omega

theorem index : Index S 2 := by
  constructor
  · apply covers_of_atoms
    intro x hx
    have h := (atoms.2 x).mpr hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    refine ⟨8,x-8,⟨least_pos.1.1,?_⟩,sums.mpr (by omega),by omega⟩
    intro t ht
    change mem (8+t)
    rw [sums] at ht; unfold mem; omega
  intro cov
  obtain ⟨a,u,ha,_,ee⟩ := cov 8 least_pos.1
  have hm : mem a := ha.1
  have hh : mem (a+(2+(2+1))) := ha.2 _ (.cons ((offsets (x:=2)).mpr (by omega))
    (.cons ((offsets (x:=2)).mpr (by omega)) (.cons ((offsets (x:=1)).mpr (by omega)) .nil)))
  unfold mem at hm hh; omega
end Eight

namespace Seventeen
theorem small (h : SumB S 2 t) : t≤2 ∨ 21≤t := by
  obtain ⟨a,b,ha,hb,rfl⟩ := sum_two_iff.mp h
  rw [offsets] at ha hb; omega

theorem start (he : x=17 ∨ x=22) : I S 2 x := by
  refine ⟨by change mem x; unfold mem; omega,?_⟩
  intro t ht
  obtain ⟨a,b,ha,hb,eq⟩ := sum_two_iff.mp ht
  rw [offsets] at ha hb
  change mem (x+t)
  unfold mem; omega

theorem index : Index S 2 := by
  have step : B S 1 := offsets.mpr (by omega)
  constructor
  · apply covers_of_atoms
    intro x hx
    have h := (atoms.2 x).mpr hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    let u := if x≤19 then 17 else 22
    have hu : u=17 ∨ u=22 := by unfold u; split <;> omega
    have hx' : u≤x ∧ x-u≤2 := by unfold u; split <;> omega
    have hh := repeatStep step (x-u)
    rw [Nat.mul_one] at hh
    exact ⟨u,x-u,start hu,pad hh hx'.2,by omega⟩
  intro cov
  obtain ⟨a,u,ha,_,eq⟩ := cov 17 least_pos.1
  have hm : mem a := ha.1
  have hh : mem (a+3) := ha.2 _ (.cons step (.cons step (.cons step .nil)))
  unfold mem at hm hh; omega

theorem no_shift : ¬Translate S 2 17 := by
  intro h
  obtain ⟨y,⟨t,u,ht,hu,ey⟩,eq⟩ := (h 22).mp (by change mem 22 ∧ _; unfold mem; omega)
  have := small ht
  change mem u at hu
  unfold mem at hu
  omega
end Seventeen

namespace Four
theorem closed : ClosedOffsets S := by
  intro t ht x hx
  rw [offsets] at ht
  change mem x ∧ 0<x at hx
  change mem (x+t) ∧ 0<x+t
  unfold mem at hx ⊢
  omega

theorem counterexample : Principal S 4 ∧ LiftEquation S 4 ∧
    ¬∃ d, 0<d ∧ Arithmetic S 4 d 4 := by
  have tr := med_translate least_pos atoms rfl closed
    ⟨2,offsets.mpr (by omega),by omega⟩ (by decide : 2≤2)
  have pr := translate_principal tr
  refine ⟨pr,(lift_equation least_pos pr (by omega : 1≤4)).mpr ?_,?_⟩
  · rintro x ⟨⟨k,hk⟩,_⟩ _
    exact closed_power closed least_pos.1 hk
  rintro ⟨d,dp,ar⟩
  have at1 := (atoms.2 _).mpr ((ar _).mpr ⟨1,by omega,rfl⟩)
  have at3 := (atoms.2 _).mpr ((ar _).mpr ⟨3,by omega,rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at at1 at3
  omega
end Four

end TraceIndex
