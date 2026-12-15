import Arithmetic
namespace TraceIndex
variable {S : Semigroup} {e v q x y z a d f i j t u n : Nat} {G : List Nat}

structure Edge (S : Semigroup) (q e f d : Nat) : Prop where
  positive : 2 ≤ q
  index : Index S q
  least : LeastPos S e
  escape : Escape S f
  pf : PF S f
  unique : ∀ x, Escape S x → x=f
  last : S.F=f+d
  dp : 0<d
  only : ∀ x, Bottom (M S) e x → ¬ Atom S x → x=e+f ∨ x=e+S.F

theorem edge_exists (he : LeastPos S e) (idx : Index S q) (hq : 2 ≤ q)
    (hg : Atoms S G) (small : e=G.length+2) : ∃ f d, Edge S q e f d := by
  obtain ⟨f,hf,esc,uniq⟩ := escape_unique he idx hq hg small
  have lt := escape_lt esc
  refine ⟨f,S.F-f,hq,idx,he,esc,hf,uniq,by omega,by omega,?_⟩
  intro x hx hn
  by_cases eq : x=e+f ∨ x=e+S.F
  · exact eq
  obtain ⟨h1,h2⟩ := shifted_escape he idx hq esc
  have nd : (x::(e+f)::(e+S.F)::G).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,hg.2]
    exact ⟨by rintro (h|h|h) <;> first | omega | exact hn h,
      by rintro (h|h); omega; exact h1.2 h,h2.2,hg.1⟩
  have up : ∀ t, M S t → M S (t+e) := fun t ht =>
    ⟨S.add ht.1 he.1.1,by have := ht.2; omega⟩
  have le := bottom_bound he.1.2 up nd (by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl|rfl|rfl|h
    · exact hx
    · exact h1.1
    · exact h2.1
    have ha := (hg.2 _).mp h
    exact ⟨ha.1,fun ⟨y,hy,ey⟩ => ha.2 _ _ hy he.1 ey⟩)
  simp only [List.length_cons] at le
  omega

theorem Edge.step (E : Edge S q e f d) : B S d := ⟨f,E.pf,E.last.symm⟩

theorem Edge.last_step (E : Edge S q e f d)
    (hx : M S x) (hy : B S y) (he : f=x+y) : y=d := by
  have hp : 0<y := by
    by_cases hz : y=0
    · exact False.elim (E.pf.1 (by rw [he,hz,Nat.add_zero]; exact hx.1))
    omega
  obtain ⟨w,hw,ew⟩ := hy
  have le := E.last
  have hh := (least_start E.least E.index (by have := E.positive; omega)).2 d
    (pad (.cons E.step .nil) (by have := E.positive; omega))
  have ea := E.least.1.2
  have hb := shifted_bottom E.least hw.1 hx (y:=e+d) ⟨hh,by omega⟩ (by omega)
  have := E.only _ hb.1 hb.2
  omega

theorem Edge.ordinary (E : Edge S q e f d) (hy : B S y) (ne : y ≠ d) :
    Preserves S y := by
  intro x hx
  have := hx.2
  refine ⟨Classical.byContradiction (fun gap => ?_),by omega⟩
  have eq := E.unique _ ⟨gap,x,y,hx,hy,rfl⟩
  exact ne (E.last_step hx hy eq.symm)

theorem Edge.simple (E : Edge S q e f d) : Simple S d := by
  refine ⟨E.step,E.dp,?_⟩
  intro y hy
  by_cases eq : y=d
  · exact .inr ⟨0,fun _ h => h,eq⟩
  exact .inl (E.ordinary hy eq)

theorem Edge.diff (E : Edge S q e f d) : ∃ y, M S y ∧ f=y+d := by
  obtain ⟨_,y,z,hy,hz,ee⟩ := E.escape
  have := E.last_step hy hz ee
  exact ⟨y,hy,by omega⟩

theorem Edge.shift (E : Edge S q e f d) (hx : M S x) (hy : B S y) :
    M S (x+y) ∨ x+y=f := by
  by_cases h : S.H (x+y)
  · exact .inl ⟨h,by have := hx.2; omega⟩
  exact .inr (E.unique _ ⟨h,x,y,hx,hy,rfl⟩)

theorem Edge.forever_or_end (E : Edge S q e f d) (hx : M S x) (n : Nat) :
    Run S d n x ∨ ∃ i, i<n ∧ f=x+(i+1)*d := by
  induction n with
  | zero =>
    left
    intro i hi
    simpa [show i=0 by omega] using hx
  | succ n ih =>
    rcases ih with run|⟨i,hi,he⟩
    · rcases E.shift (run _ (Nat.le_refl _)) E.step with hm|he
      · left
        intro i hi
        by_cases it : i≤n
        · exact run i it
        rw [show i=n+1 by omega,Nat.succ_mul,← Nat.add_assoc]
        exact hm
      exact .inr ⟨n,by omega,by rw [Nat.succ_mul]; omega⟩
    exact .inr ⟨i,by omega,he⟩

theorem Edge.finite_block (E : Edge S q e f d) :
    ∃ a, Block S d q a ∧ f=a+(q+1)*d := by
  have hq := E.positive
  obtain ⟨y,hy,ey⟩ := E.diff
  obtain ⟨a,i,hr,hi,eq⟩ := (trace_runs E.simple (by omega : 1 ≤ q)).mp (E.index.1 _ hy)
  have ei : i=q := by
    by_cases lt : i<q
    · exact False.elim (E.pf.1 (by
        rw [show f=a+(i+1)*d by rw [Nat.succ_mul]; omega]
        exact (hr _ lt).1))
    omega
  subst i
  have ef : f=a+(q+1)*d := by rw [Nat.succ_mul]; omega
  refine ⟨a,⟨hr,?_,by rw [← ef]; exact fun h => E.pf.1 h.1⟩,ef⟩
  intro u hu eu
  apply E.index.2
  have rr : Run S d (q+1) u := by
    intro j hj
    cases j with
    | zero => simpa using hu
    | succ j =>
      rw [Nat.succ_mul,show u+(j*d+d)=a+j*d by omega]
      exact hr j (by omega)
  intro z hz
  rw [trace_runs E.simple (by omega : 1 ≤ q+1)]
  rcases E.forever_or_end hz (q+1) with run|⟨k,lt,ek⟩
  · exact ⟨z,0,run,by omega,by simp⟩
  have ee : (q+1)*d=(q-k)*d+(k+1)*d := by rw [← Nat.add_mul,show q-k+(k+1)=q+1 by omega]
  exact ⟨u,q-k+1,rr,by omega,by rw [Nat.succ_mul]; omega⟩

end TraceIndex
