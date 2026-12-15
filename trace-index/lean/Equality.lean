import EdgeCount
namespace TraceIndex
variable {S : Semigroup} {e v q x y z f d n : Nat} {G : List Nat}

def ClosedOffsets (S : Semigroup) := ∀ x, B S x → Preserves S x
def SquareReduces (S : Semigroup) (e : Nat) :=
  ∀ x y, M S x → M S y → ∃ z, M S z ∧ x+y=e+z

theorem square_iff (he : LeastPos S e) (hg : Atoms S G) :
    SquareReduces S e ↔ G.length=e := by
  have up : ∀ t, M S t → M S (t+e) := fun t ht =>
    ⟨S.add ht.1 he.1.1,by have := ht.2; omega⟩
  have inc : ∀ x, x ∈ G → Bottom (M S) e x := by
    intro x hx
    have hat := (hg.2 x).mp hx
    exact ⟨hat.1,fun ⟨y,hy,ey⟩ => hat.2 _ _ hy he.1 ey⟩
  constructor
  · intro red
    have le := bottom_bound he.1.2 up hg.1 inc
    have ge := shorter (A := List.range e) (B := G.map (fun i => i%e))
      (by apply List.nodup_range) (by
        intro i hi
        have ep := he.1.2
        let y := i+e*(S.F+1)
        have hm := Nat.mul_le_mul_right (S.F+1) ep
        rw [Nat.one_mul] at hm
        have my : M S y := ⟨S.conductor _ (by unfold y; omega),by unfold y; omega⟩
        have ty : y%e=i := by unfold y; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (List.mem_range.mp hi)]
        obtain ⟨x,⟨hx,ex⟩,mn⟩ := least (P:=fun t => M S t ∧ t%e=i) (x:=y) ⟨my,ty⟩
        refine List.mem_map.mpr ⟨x,(hg.2 _).mpr ⟨hx,?_⟩,ex⟩
        intro u v hu hv ee
        obtain ⟨z,hz,ez⟩ := red u v hu hv
        have rem : z%e=i := by rw [ee,ez,Nat.add_comm e,Nat.add_mod_right] at ex; exact ex
        have := mn _ ⟨hz,rem⟩
        omega)
    rw [List.length_range,List.length_map] at ge
    omega
  intro eq x y hx hy
  by_cases h : ∃ z, M S z ∧ x+y=e+z
  · exact h
  have no : x+y ∉ G := fun h' => ((hg.2 _).mp h').2 x y hx hy rfl
  have bt : Bottom (M S) e (x+y) :=
    ⟨⟨S.add hx.1 hy.1,by have := hx.2; omega⟩,fun ⟨z,hz,ez⟩ => h ⟨z,hz,by omega⟩⟩
  have le := bottom_bound he.1.2 up (List.nodup_cons.mpr ⟨no,hg.1⟩) (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact bt
    exact inc t ht)
  rw [List.length_cons] at le
  omega

theorem closed_power (cl : ClosedOffsets S) (hx : M S x) (hy : Power S q y) :
    M S (x+y) := by
  obtain ⟨t,h,ht,hh,rfl⟩ := hy
  have aux : ∀ n t, SumB S n t → M S (x+t) := by
    intro n s hs
    induction hs with
    | nil => exact hx
    | @cons _ s b hb _ ih =>
      rw [Nat.add_comm b s,← Nat.add_assoc]
      exact cl _ hb _ ih
  have hm := aux _ _ ht
  rw [← Nat.add_assoc]
  exact ⟨S.add hm.1 hh,by have := hm.2; omega⟩

theorem closed_infinite (cl : ClosedOffsets S) (n : Nat) : Covers S n := by
  intro x hx
  exact ⟨x,0,⟨hx.1,fun t ht => (closed_power cl hx (power_of_sum ht)).1⟩,pad .nil (by omega),rfl⟩

theorem closed_transfer (cl : ClosedOffsets S) (hb : B S x) (px : 0<x) :
    PF S x := by
  exact ⟨step_gap S hb px,fun y hy => by rw [Nat.add_comm]; exact (cl x hb y hy).1⟩

theorem med_translate (he : LeastPos S e) (hg : Atoms S G) (med : G.length=e)
    (cl : ClosedOffsets S) (pos : ∃ z, B S z ∧ 0<z) (hq : 2≤q) :
    Translate S q e := by
  intro x
  constructor
  · intro hx
    let t := x-e
    have ex : x=e+t := by unfold t; have := he.2 _ hx; omega
    refine ⟨t,?_,ex⟩
    by_cases ht : S.H t
    · exact ⟨0,t,pad .nil (by omega),ht,by omega⟩
    have pf : PF S t := by
      refine ⟨ht,?_⟩
      intro y hy
      obtain ⟨z,hz,ez⟩ := (square_iff he hg).mpr med x y hx hy
      rw [show t+y=z by omega]; exact hz.1
    have lt := pf_le pf
    by_cases eq : t=S.F
    · obtain ⟨z,hz,pz⟩ := pos
      have hf := closed_transfer cl hz pz
      have le := pf_le hf
      have hc : B S (S.F-z) := ⟨_,hf,by omega⟩
      exact ⟨_,0,pad (.cons hz (.cons hc .nil)) hq,S.zero,by omega⟩
    have hc : B S (S.F-t) := ⟨_,pf,by omega⟩
    have hb : B S t := ⟨_,closed_transfer cl hc (by omega),by omega⟩
    exact ⟨_,0,pad (.cons hb .nil) (by omega),S.zero,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact closed_power cl he.1 hy

theorem translate_cover (ht : Translate S q e) : Covers S q := by
  have hi : I S q e := ⟨(translate_least ht).1.1,fun t h =>
    ((ht _).mpr ⟨_,power_of_sum h,rfl⟩).1⟩
  intro x hx
  obtain ⟨y,⟨t,h,hs,hh,he⟩,ex⟩ := (ht x).mp hx
  refine ⟨e+h,t,⟨S.add hi.1 hh,?_⟩,hs,by omega⟩
  intro u hu
  rw [show e+h+u=e+u+h by omega]
  exact S.add (hi.2 _ hu) hh


theorem translated_closed (ht : Translate S q e) (pos : ∃ z, B S z ∧ 0<z)
    (hc : Covers S (q+1)) : ClosedOffsets S := by
  obtain ⟨z,hz,pz⟩ := pos
  have he := translate_least ht
  obtain ⟨u,t,hu,_,ee⟩ := hc _ he.1
  have pu : 0<u := by
    by_cases h : u=0
    · have hmem := hu.2 z (pad (.cons hz .nil) (by omega))
      rw [h,Nat.zero_add] at hmem
      exact False.elim (step_gap S hz pz hmem)
    omega
  have := he.2 _ ⟨hu.1,pu⟩
  have eq : u=e := by omega
  subst u
  intro b hb x hx
  obtain ⟨y,⟨v,w,hv,hw,ey⟩,ex⟩ := (ht _).mp hx
  have h := hu.2 _ (.cons hb hv)
  exact ⟨by rw [show x+b=e+(b+v)+w by omega]; exact S.add h hw,
    by have := hx.2; omega⟩

theorem translated_med (ht : Translate S q e) (hg : Atoms S G)
    (cl : ClosedOffsets S) : G.length=e := by
  apply (square_iff (translate_least ht) hg).mp
  intro x y hx hy
  obtain ⟨z,hz,ez⟩ := (ht x).mp hx
  exact ⟨_,closed_power cl hy hz,by omega⟩

theorem translate_positive (ht : Translate S q e) (hg : Atoms S G)
    (hv : G.length=q+2) : ∃ z, B S z ∧ 0<z := by
  by_cases h : ∃ z, B S z ∧ 0<z
  · exact h
  have zero : ∀ n t, SumB S n t → t=0 := by
    intro n t hsum
    induction hsum with
    | nil => rfl
    | @cons _ _ b hb _ ih =>
      have : b=0 := Nat.eq_zero_of_not_pos (fun hp => h ⟨b,hb,hp⟩)
      omega
  have le := shorter (B:=[e]) hg.1 (by
    intro x hx
    have ha := (hg.2 _).mp hx
    obtain ⟨y,⟨t,z,hsum,hz,ey⟩,ex⟩ := (ht x).mp ha.1
    have := zero _ _ hsum
    by_cases eq : z=0
    · simp; omega
    exact False.elim (ha.2 _ _ (translate_least ht).1 ⟨hz,by omega⟩ (by omega)))
  simp at le; omega

/-- Corollary 5.2 at the exponent level. The first disjunct selects the
type-three rows in the finite-index classification. -/
theorem translation_criterion (he : LeastPos S e) (hg : Atoms S G)
    (hq : 2≤q) (hv : G.length=q+2) :
    Translate S q e ↔ (Index S q ∧ Count (B S) 3) ∨
      (G.length=e ∧ ClosedOffsets S ∧ ∃ z, B S z ∧ 0<z) := by
  constructor
  · intro ht
    by_cases hc : Covers S (q+1)
    · have pos := translate_positive ht hg hv
      have cl := translated_closed ht pos hc
      exact .inr ⟨translated_med ht hg cl,cl,pos⟩
    have idx : Index S q := ⟨translate_cover ht,hc⟩
    obtain ⟨r,hr,_,_,eq,_⟩ := numerical_main idx hq hg hv
    have er := (eq _ he).mpr ht
    exact .inl ⟨idx,er ▸ hr⟩
  rintro (⟨idx,ht⟩|⟨eq,cl,pos⟩)
  · obtain ⟨r,hr,_,_,hh,_⟩ := numerical_main idx hq hg hv
    exact (hh _ he).mp (count_unique hr ht)
  exact med_translate he hg eq cl pos hq

end TraceIndex
