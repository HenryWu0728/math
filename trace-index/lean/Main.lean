import Powers
namespace TraceIndex
variable {S : Semigroup} {q g a d b n i j t k u v w x y z e : Nat} {G : List Nat}

def LeastPos (S : Semigroup) (e : Nat) := M S e ∧ ∀ t, M S t → e ≤ t

theorem translation (D : Data S q g a d b)
    (extraPower : ∃ x, Power S q x ∧ b=a+x) : Translate S q a := by
  intro x
  constructor
  · induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases split : ∃ u v, M S u ∧ M S v ∧ x=u+v
      · obtain ⟨u,v,hu,hv,he⟩ := split
        have := hv.2
        obtain ⟨t,ht,et⟩ := ih u (by omega) hu
        exact ⟨_,power_add ht hv.1,by omega⟩
      have hat : Atom S x := ⟨hx,fun u v hu hv he => split ⟨u,v,hu,hv,he⟩⟩
      rcases (D.layout x).mp hat with ⟨i,hi,ei⟩|he
      · exact ⟨_,power_of_sum (pad (repeatStep D.progression.step i) (by omega)),ei⟩
      rwa [he]
  rintro ⟨y,hy,rfl⟩
  exact moved_mem D.progression hy (Nat.le_refl _)

theorem translate_least (h : Translate S q e) : LeastPos S e := by
  refine ⟨(h e).mpr ⟨0,power_zero S q,rfl⟩,?_⟩
  intro x hx
  obtain ⟨y,_,he⟩ := (h x).mp hx
  omega

theorem translate_atoms (h : Translate S q e) :
    Atom S x ↔ ∃ y, Minimal S q y ∧ x=e+y := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := (h x).mp hx.1
    refine ⟨y,⟨hy,?_⟩,he⟩
    rintro ⟨u,v,hu,hv,ee⟩
    exact hx.2 (e+u) v ((h _).mpr ⟨u,hu,rfl⟩) hv (by omega)
  rintro ⟨y,⟨hy,hn⟩,he⟩
  refine ⟨(h x).mpr ⟨_,hy,he⟩,?_⟩
  intro u v hu hv ee
  obtain ⟨t,ht,et⟩ := (h u).mp hu
  exact hn ⟨_,_,ht,hv,by omega⟩

theorem no_translation (D : Data S q g a d b) (two : Two S d) :
    ¬ ∃ e, Translate S q e := by
  rintro ⟨e,h⟩
  have wa := D.progression
  have less := (translate_least h).2 _ (ap_atom wa)
  have step : ∀ t, Atom S t → ∃ i, i ≤ q ∧ t=e+i*d := by
    intro t ht
    obtain ⟨y,hy,he⟩ := (translate_atoms h).mp ht
    obtain ⟨i,hi,rfl⟩ := (pure_iff wa two (Nat.le_refl _)).mp hy
    exact ⟨i,hi,he⟩
  obtain ⟨i,hi,hx⟩ := step _ (wa.atoms q (Nat.le_refl _))
  have hm := Nat.mul_le_mul_right d hi
  obtain ⟨j,hj,hb⟩ := step _ ((D.layout b).mpr (.inr rfl))
  exact D.outside ⟨j,by omega,by omega⟩

theorem count_two (dp : 0 < d) (two : Two S d) : Count (B S) 2 := by
  refine ⟨[0,d],by simp; omega,rfl,?_⟩
  intro x
  simp [two x]

theorem count_three (dp : 0 < d) (dz : d < z) (three : Three S d z) :
    Count (B S) 3 := by
  refine ⟨[0,d,z],by simp; omega,rfl,?_⟩
  intro x
  simp [three x]

theorem shorter {A B : List Nat} (hn : A.Nodup) (hs : ∀ x, x ∈ A → x ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have mx := hs x (.head _)
    have sub : ∀ y, y ∈ xs → y ∈ B.erase x := by
      intro y hy
      have ne : y ≠ x := fun he => hx (he ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (hs y (.tail _ hy))
    have lt := ih hn sub
    have pos : 0 < B.length := by cases B with
      | nil => simp at mx
      | cons => simp
    rw [List.length_erase_of_mem mx] at lt
    rw [List.length_cons]
    omega

theorem count_unique {P : Nat → Prop} (h : Count P i) (h' : Count P j) : i=j := by
  obtain ⟨A,ha,rfl,ea⟩ := h
  obtain ⟨B,hb,rfl,eb⟩ := h'
  exact Nat.le_antisymm (shorter ha (fun x hx => (eb x).mpr ((ea x).mp hx)))
    (shorter hb (fun x hx => (ea x).mpr ((eb x).mp hx)))

/-- The cardinalities and translation criterion of Theorem 1.1
at the level of exponent sets. -/
theorem numerical_main (idx : Index S q) (hq : 2 ≤ q) (hG : Atoms S G)
    (hv : G.length = q+2) :
    ∃ r, Count (B S) r ∧ (r=2 ∨ r=3) ∧
      (r=3 ↔ ∃ e, Translate S q e) ∧
      (∀ e, LeastPos S e → (r=3 ↔ Translate S q e)) ∧
      ∀ j, 1 ≤ j → j ≤ q → Count (Minimal S j) (j+r-1) := by
  obtain ⟨g,a,d,b,D⟩ := necessity idx hq hG hv
  have w := D.progression
  have dp := w.pos
  have ab := (D.layout b).mpr (.inr rfl)
  have done3 : ∀ z, Three S d z → d<z → Translate S q a →
      (∀ j, 1 ≤ j → j ≤ q → Count (Minimal S j) (j+2)) →
      Count (B S) 3 ∧ (3=2 ∨ 3=3) ∧ (3=3 ↔ ∃ e, Translate S q e) ∧
      (∀ e, LeastPos S e → (3=3 ↔ Translate S q e)) ∧
      ∀ j, 1 ≤ j → j ≤ q → Count (Minimal S j) (j+3-1) := by
    intro z hz dz ht count
    refine ⟨count_three dp dz hz,.inr rfl,⟨fun _ => ⟨a,ht⟩,fun _ => rfl⟩,?_,count⟩
    intro e he
    have ha := translate_least ht
    have eq := Nat.le_antisymm (he.2 _ ha.1) (ha.2 _ he.1)
    exact ⟨fun _ => eq.symm ▸ ht,fun _ => rfl⟩
  cases mode D with
  | binary ht =>
    have no := no_translation D ht
    refine ⟨2,count_two dp ht,.inl rfl,⟨by intro h; omega,fun he => False.elim (no he)⟩,?_,?_⟩
    · intro e _
      exact ⟨by intro h; omega,fun he => False.elim (no ⟨_,he⟩)⟩
    intro j _ hj
    exact count_pure dp (fun _ => pure_iff w ht hj)
  | @fixed z ht dz eb mix pair =>
    rw [eb] at ab
    have hm := (fixed_iff w (Nat.le_refl q) (by omega) ht ab mix pair (x := z)).mpr (.inr rfl)
    refine ⟨3,done3 z ht dz (translation D ⟨_,hm.1,eb⟩) ?_⟩
    intro j pos hj
    apply count_extra dp (fun _ => fixed_iff w hj pos ht ab mix pair)
    rintro ⟨i,hi,he⟩
    exact D.outside ⟨i,by omega,by omega⟩
  | @moving z ht dz eb mix pair =>
    rw [eb] at ab
    have hm := (moving_iff w (Nat.le_refl q) (by omega) ht ab mix pair
      (x := z+(q-1)*d)).mpr (.inr rfl)
    refine ⟨3,done3 z ht dz (translation D ⟨_,hm.1,eb⟩) ?_⟩
    intro j pos hj
    apply count_extra dp (fun _ => moving_iff w hj pos ht ab mix pair)
    rintro ⟨i,hi,he⟩
    have := Nat.mul_le_mul_right d hi
    have eq : (j-1)*d+d=j*d := by rw [← Nat.succ_mul,show (j-1).succ=j by omega]
    omega
end TraceIndex
