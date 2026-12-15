import EdgePowers
namespace TraceIndex
variable {S : Semigroup} {e q x y f d i j r n : Nat} {G A : List Nat}

theorem offsets_finite (S : Semigroup) : ∃ r, Count (B S) r := by
  letI : DecidablePred (B S) := fun _ => Classical.propDecidable _
  let L := (List.range (S.F+1)).filter (fun x => decide (B S x))
  have nd : (List.range (S.F+1)).Nodup := by apply List.nodup_range
  refine ⟨_,L,nd.filter _,rfl,?_⟩
  intro x
  simp only [L,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
  obtain ⟨_,_,h⟩ := hx
  omega

theorem Edge.count (E : Edge S q e f d) (hr : Count (B S) r) (hj : 1≤j) :
    Count (Minimal S j) (r-1+min j (q+2)) := by
  obtain ⟨A,ha,hsize,hmem⟩ := hr
  have rp : 1≤r := by
    have hz := (hmem 0).mpr (zero_B S)
    cases A with
    | nil => simp at hz
    | cons => rw [List.length_cons] at hsize; omega
  let m := min j (q+2)
  let L := (List.range (m-1)).map (fun k => (k+2)*d)
  have nd : L.Nodup := map_nd (by apply List.nodup_range)
    (fun _ _ _ _ he => Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right E.dp he))
  have mem : ∀ x, x ∈ L ↔ ∃ i, 2≤i ∧ i≤m ∧ x=i*d := by
    intro x
    unfold L
    rw [List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have := List.mem_range.mp hi
      exact ⟨_,by omega,by omega,rfl⟩
    rintro ⟨i,lo,hi,rfl⟩
    exact ⟨i-2,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel lo]⟩
  have dis : ∀ x, x ∈ A → x ∈ L → False := by
    intro x hx hy
    obtain ⟨i,lo,hi,rfl⟩ := (mem _).mp hy
    exact (E.new_point lo (by unfold m at hi; omega)).1
      (power_of_sum (.cons ((hmem _).mp hx) .nil))
  refine ⟨A++L,nd_append ha nd dis,?_,?_⟩
  · simp only [L,m,List.length_append,List.length_map,List.length_range]; omega
  intro x
  rw [List.mem_append,hmem,mem,E.generators hj]

theorem Edge.into (E : Edge S q e f d) (hx : Power S q x) : M S (e+x) := by
  obtain ⟨t,h,ht,hh,rfl⟩ := hx
  have ep := E.least.1.2
  rw [← Nat.add_assoc]
  exact ⟨S.add ((least_start E.least E.index (by have := E.positive; omega)).2 _ ht) hh,by omega⟩

theorem Edge.two (E : Edge S q e f d) (hx : M S x) (hy : M S y) :
    ∃ z, Extended S z ∧ x+y=e+z := by
  by_cases h : ∃ t, M S t ∧ x+y=t+e
  · obtain ⟨t,ht,et⟩ := h
    exact ⟨t,E.extended.mpr (.inl ht),by omega⟩
  have pos := hx.2
  have := E.only (x+y) ⟨⟨S.add hx.1 hy.1,by omega⟩,h⟩ (fun ha => ha.2 x y hx hy rfl)
  rcases this with h1|h2
  · exact ⟨_,E.extended.mpr (.inr (.inl rfl)),h1⟩
  exact ⟨_,E.extended.mpr (.inr (.inr rfl)),h2⟩

theorem Edge.shift_atom (E : Edge S q e f d) (hx : Minimal S q x) : Atom S (e+x) := by
  refine ⟨E.into hx.1,?_⟩
  intro u v hu hv eq
  obtain ⟨z,hz,he⟩ := E.two hu hv
  have ne := ((E.base_iff (by have := E.positive; omega : 1≤q)).mp hx).2
  exact ne (by rwa [show x=z by omega])

theorem Edge.bound (E : Edge S q e f d) (hg : Atoms S G) (hr : Count (B S) r) :
    r+q ≤ G.length+1 ∧ (r+q=G.length+1 → Translate S q e) := by
  have hq := E.positive
  obtain ⟨A,ha,ea,ma⟩ := E.count hr (by omega : 1≤q)
  let L := A.map (fun x => e+x)
  have nd : L.Nodup := map_nd ha (fun _ _ _ _ => Nat.add_left_cancel)
  have inc : ∀ x, x ∈ L → x ∈ G := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (hg.2 _).mpr (E.shift_atom ((ma _).mp hy))
  have le := shorter nd inc
  have len : L.length=r-1+q := by simp only [L,List.length_map,ea]; omega
  refine ⟨by omega,?_⟩
  intro eq x
  constructor
  · induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases sp : ∃ u v, M S u ∧ M S v ∧ x=u+v
      · obtain ⟨u,v,hu,hv,he⟩ := sp
        have := hv.2
        obtain ⟨t,ht,et⟩ := ih u (by omega) hu
        exact ⟨_,power_add ht hv.1,by omega⟩
      have mem : x ∈ G := (hg.2 _).mpr ⟨hx,fun u v hu hv he => sp ⟨u,v,hu,hv,he⟩⟩
      have xl : x ∈ L := by
        by_cases ht : x ∈ L
        · exact ht
        have lt := shorter (B:=G) (List.nodup_cons.mpr ⟨ht,nd⟩)
          (by intro z hz; rcases List.mem_cons.mp hz with rfl|h; exact mem; exact inc _ h)
        rw [List.length_cons] at lt
        omega
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp xl
      exact ⟨_,((ma _).mp hy).1,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact E.into hy

theorem Edge.principal_count (E : Edge S q e f d) (hr : Count (B S) r)
    (pr : Principal S e) : e ≤ r-1+(q+2) := by
  obtain ⟨A,_,ea,ma⟩ := E.count hr (by omega : 1≤q+2)
  have le := shorter (A := List.range e) (B := A.map (fun x => x%e))
    (by apply List.nodup_range) (by
      intro i hi
      obtain ⟨x,hx,eq⟩ := over_bottom E.least.1.2 (List.mem_range.mp hi) S
      refine List.mem_map.mpr ⟨x,(ma _).mpr ((E.base_iff (by omega)).mpr ⟨E.over_power hx.1,?_⟩),eq⟩
      rintro ⟨y,z,hy,hz,he⟩
      obtain ⟨t,ht,ey⟩ := pr y hy
      exact hx.2 ⟨_,over_add ht hz,by omega⟩)
  rw [List.length_range,List.length_map,ea] at le
  omega

theorem theorem_7_1 (he : LeastPos S e) (idx : Index S q) (hq : 2 ≤ q)
    (hg : Atoms S G) (small : e=G.length+2) (hr : Count (B S) r) :
    FirstStable S (q+2) ∧
    (∀ j, 1≤j → Count (Minimal S j) (r-1+min j (q+2))) ∧
    r+q ≤ G.length+1 ∧ (r+q=G.length+1 ↔ Translate S q e) ∧
    (Translate S q e ↔ Principal S e) := by
  obtain ⟨f,d,E⟩ := edge_exists he idx hq hg small
  obtain ⟨le,eq⟩ := E.bound hg hr
  have fromPr : Principal S e → r+q=G.length+1 := by
    intro pr
    have := E.principal_count hr pr
    have := finite_bound idx (by omega) hg
    omega
  have toPr : Translate S q e → Principal S e := by
    intro ht x hx
    obtain ⟨y,hy,ey⟩ := (ht x).mp hx
    exact ⟨y,⟨_,hy⟩,ey⟩
  exact ⟨E.stable,fun j hj => E.count hr hj,le,⟨eq,fun h => fromPr (toPr h)⟩,
    ⟨toPr,fun h => eq (fromPr h)⟩⟩
end TraceIndex
