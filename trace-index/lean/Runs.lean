import Main
namespace TraceIndex
variable {S : Semigroup} {q a d b n l i j t x y z g : Nat}

def Preserves (S : Semigroup) (x : Nat) := ∀ m, M S m → M S (m+x)
def Simple (S : Semigroup) (d : Nat) :=
  B S d ∧ 0 < d ∧ ∀ c, B S c → Preserves S c ∨ ∃ z, Preserves S z ∧ c=d+z
def Run (S : Semigroup) (d n x : Nat) := ∀ i, i ≤ n → M S (x+i*d)

theorem pf_preserves (h : PF S z) : Preserves S z := by
  intro m hm
  have := hm.2
  exact ⟨by rw [Nat.add_comm]; exact h.2 m hm,by omega⟩

theorem binary_simple (h : Two S d) (dp : 0<d) : Simple S d := by
  have hz : Preserves S 0 := fun _ hm => hm
  refine ⟨(h d).mpr (.inr rfl),dp,?_⟩
  intro c hc
  rcases (h c).mp hc with e|e
  · rw [e]; exact .inl hz
  exact .inr ⟨0,hz,e⟩

theorem three_simple (h : Three S d z) (dp : 0<d)
    (hh : Preserves S z ∨ ∃ u, Preserves S u ∧ z=d+u) : Simple S d := by
  have hz : Preserves S 0 := fun _ hm => hm
  refine ⟨(h d).mpr (.inr (.inl rfl)),dp,?_⟩
  intro c hc
  rcases (h c).mp hc with e|e|e
  · rw [e]; exact .inl hz
  · exact .inr ⟨0,hz,e⟩
  rwa [e]

theorem simple_sum (s : Simple S d) (h : SumB S n x) :
    ∃ i z, i ≤ n ∧ Preserves S z ∧ x=i*d+z := by
  induction h with
  | nil => exact ⟨0,0,by omega,fun _ hm => hm,by simp⟩
  | @cons n t c hc _ ih =>
    obtain ⟨i,z,hi,hz,he⟩ := ih
    rcases s.2.2 c hc with hm|⟨u,hu,eu⟩
    · exact ⟨i,z+c,by omega,fun m h => by rw [← Nat.add_assoc]; exact hm _ (hz _ h),by omega⟩
    exact ⟨i+1,z+u,by omega,fun m h => by rw [← Nat.add_assoc]; exact hu _ (hz _ h),
      by rw [Nat.succ_mul]; omega⟩

theorem run_iff (s : Simple S d) (pos : 1 ≤ n) : I S n x ↔ Run S d n x := by
  constructor
  · intro h i hi
    have hp : 0 < x := by
      by_cases hz : x=0
      · have he := h.2 d (pad (.cons s.1 .nil) pos)
        rw [hz,Nat.zero_add] at he
        exact False.elim (step_gap S s.1 s.2.1 he)
      omega
    exact ⟨h.2 _ (pad (repeatStep s.1 i) hi),by omega⟩
  intro h
  refine ⟨by simpa using (h 0 (by omega)).1,?_⟩
  intro t ht
  obtain ⟨i,z,hi,hz,he⟩ := simple_sum s ht
  rw [he,← Nat.add_assoc]
  exact (hz _ (h i hi)).1

/-- All positive traces, including infinite runs, via finite windows. -/
theorem trace_runs (s : Simple S d) (pos : 1 ≤ n) :
    T S n x ↔ ∃ y i, Run S d n y ∧ i ≤ n ∧ x=y+i*d := by
  constructor
  · rintro ⟨y,t,hy,ht,he⟩
    obtain ⟨i,z,hi,hz,et⟩ := simple_sum s ht
    refine ⟨y+z,i,?_,hi,by omega⟩
    intro j hj
    rw [show y+z+j*d=y+j*d+z by omega]
    exact hz _ ((run_iff s pos).mp hy j hj)
  rintro ⟨y,i,hy,hi,he⟩
  exact ⟨y,_,(run_iff s pos).mpr hy,pad (repeatStep s.1 i) hi,he⟩

theorem index_from_runs (hq : 2 ≤ q) (L : Layout S q a d b)
    (s : Simple S d) (gap : ¬ S.H (a+(q+1)*d))
    (left : ∀ x, M S x → a ≠ x+d)
    (endpt : ∃ y i, Run S d q y ∧ i ≤ q ∧ b=y+i*d) : Index S q := by
  have ha := ((L a).mpr (.inl ⟨0,by omega,by simp⟩)).1
  constructor
  · apply covers_of_atoms
    intro x hx
    rw [trace_runs s (by omega : 1 ≤ q)]
    rcases (L _).mp hx with ⟨i,hi,he⟩|he
    · exact ⟨a,i,fun j hj => ((L _).mpr (.inl ⟨j,by omega,rfl⟩)).1,by omega,he⟩
    rwa [he]
  intro hh
  obtain ⟨x,i,hr,hi,he⟩ := (trace_runs s (by omega : 1 ≤ q+1)).mp (hh _ ha)
  cases i with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at he
    rw [he] at gap
    exact gap (hr _ (Nat.le_refl _)).1
  | succ i =>
    rw [Nat.succ_mul,← Nat.add_assoc] at he
    exact left _ (hr i (by omega)) he

theorem no_left (L : Layout S q a d b) (dp : 0<d) (hb : a < b+d)
    (hx : M S x) : a ≠ x+d := by
  intro h
  by_cases lt : x < b
  · obtain ⟨m,i,_,e⟩ := below L hx lt
    rw [Nat.succ_mul] at e; omega
  omega

end TraceIndex
