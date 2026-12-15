import TraceLaw
namespace TraceIndex
variable {S : Semigroup} {q g a b d i j k w x y n p : Nat}

theorem trace_square (sm : Simple S d) (hc : Covers S q) (hq : 2≤q)
    (hx : M S x) (hy : M S y) : T S (2*q) (x+y) := by
  obtain ⟨u,i,hu,hi,ex⟩ := (trace_runs sm (by omega : 1≤q)).mp (hc x hx)
  obtain ⟨v,j,hv,hj,ey⟩ := (trace_runs sm (by omega : 1≤q)).mp (hc y hy)
  refine (trace_runs sm (by omega : 1≤2*q)).mpr
    ⟨u+v,i+j,?_,by omega,by rw [Nat.add_mul]; omega⟩
  intro k hk
  have h := hu (min k q) (by omega)
  have l := hv (k-min k q) (by omega)
  have eq : u+v+k*d=(u+min k q*d)+(v+(k-min k q)*d) := by
    have e : min k q*d+(k-min k q)*d=k*d := by
      rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    omega
  rw [eq]
  exact ⟨S.add h.1 l.1,by have := h.2; omega⟩

theorem exceptional_trace (D : Data S q g a d b) : a<b+d ∧ T S (2*q) b := by
  have sm := data_simple D
  have hq := D.qpos
  have dp := D.progression.pos
  have pa := D.progression.witness.positive
  have mb := ((D.layout _).mpr (.inr rfl)).1
  have minus : ∀ n, 2 ≤ n → b+d=n*a → a<b+d ∧ T S (2*q) b := by
    intro n hn eb
    have := Nat.mul_le_mul_right a hn
    refine ⟨by omega,(trace_runs sm (by omega : 1≤2*q)).mpr ⟨b,0,?_,by omega,by simp⟩⟩
    intro i hi
    cases i with
    | zero => simpa using mb
    | succ i =>
      have := Nat.mul_le_mul_right q hn
      rw [Nat.succ_mul,show b+(i*d+d)=n*a+i*d by omega]
      exact ⟨pure_C D.layout (by omega),by omega⟩
  have plus : ∀ p, 2 ≤ p → b=p*a+(p*q+1)*d → a<b+d ∧ T S (2*q) b := by
    intro p hp eb
    have := Nat.mul_le_mul_right a hp
    have := Nat.mul_le_mul_right q hp
    refine ⟨by omega,trace_anti (by omega : 2*q≤p*q+1)
      ((trace_runs sm (by omega : 1≤p*q+1)).mpr ⟨p*a,p*q+1,?_,by omega,eb⟩)⟩
    intro i hi
    by_cases h : i≤p*q
    · exact ⟨pure_C D.layout h,by omega⟩
    rw [show i=p*q+1 by omega,← eb]
    exact mb
  cases D.table with
  | A hn _ _ eb _ _ _ | B' hn _ eb _ _ _ _ => exact minus _ hn eb
  | C hp eb _ _ | D hp _ eb _ _ => exact plus _ hp eb

theorem first_block (D : Data S q g a d b) : Block S d q a :=
  ⟨fun i hi => (D.progression.atoms i hi).1,
    fun _ => no_left D.layout D.progression.pos (exceptional_trace D).1,
    fun h => D.progression.missing h.1⟩

/-- The final trace identity in §4. The positive translates of b
are already sums of two positive exponents. -/
theorem middle_trace (hq : 2≤q) (f : Family S q a d b) (lo : q<j) (hi : j≤2*q) :
    T S j x ↔ (∃ u v, M S u ∧ M S v ∧ x=u+v) ∨ x=b := by
  obtain ⟨g,D⟩ := obtain_data hq f
  have V := sufficiency hq f
  constructor
  · intro ht
    obtain ⟨y,i,hr,hj,ex⟩ := (trace_runs V.simple (by omega : 1≤j)).mp ht
    have hm : M S x := by rw [ex]; exact hr _ hj
    by_cases split : ∃ u v, M S u ∧ M S v ∧ x=u+v
    · exact .inl split
    have hat : Atom S x := ⟨hm,fun u v hu hv e => split ⟨u,v,hu,hv,e⟩⟩
    rcases (D.layout x).mp hat with ⟨k,hk,rfl⟩|e
    · have := (block_iff V.simple (by omega : 1≤j) (first_block D) (by omega : k≤q)).mp ht
      omega
    exact .inr e
  rintro (⟨u,v,hu,hv,rfl⟩|rfl)
  · exact trace_anti hi (trace_square V.simple V.index.1 hq hu hv)
  exact trace_anti hi (exceptional_trace D).2

end TraceIndex
