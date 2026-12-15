import NormalForms
namespace TraceIndex
variable {S : Semigroup} {q e f d a i j x y r : Nat} {G : List Nat}

theorem Edge.paired_atom (E : Edge S q e f d) (hx : M S x) (hy : M S y)
    (he : x+y=e+f) : Atom S x := by
  refine ⟨hx,?_⟩
  intro u v hu hv ex
  obtain ⟨t,ht,et⟩ := E.two hu hv
  have := hy.2
  have := E.last
  have := E.dp
  rcases E.extended.mp ht with hm|h|h
  · exact E.pf.1 (by rw [show f=t+y by omega]; exact S.add hm.1 hy.1)
  · omega
  omega

theorem Edge.line (E : Edge S q e f d)
    (gt : e<a) (ef : f=a+(q+1)*d) (before : ∀ t, M S t → a ≠ t+d) : Run S d (q+2) e := by
  rcases E.forever_or_end E.least.1 (q+2) with hr|⟨i,hi,eq⟩
  · exact hr
  have hlt : q+1 < i+1 := by
    by_cases h : i+1≤q+1
    · have := Nat.mul_le_mul_right d h; omega
    omega
  rw [show i=q+1 by omega,Nat.succ_mul (q+1)] at eq
  have he := E.least.1
  have ea : a=e+d := by omega
  -- A block cannot start immediately after e. This case is ruled out
  -- by the explicit left endpoint hypothesis below.
  exact False.elim (before e he ea)

theorem theorem_7_2 (E : Edge S q e f d) (hg : Atoms S G)
    (hr : Count (B S) r) (block : Block S d q a)
    (ef : f=a+(q+1)*d) (gt : e<a) :
    2*q+4 ≤ G.length ∧ r+q+q+2 ≤ G.length := by
  have dp := E.dp
  have rr := E.line gt ef block.before
  have hq := E.positive
  obtain ⟨A,ha,ea,ma⟩ := E.count hr (by omega : 1 ≤ q+2)
  have le2 : 2 ≤ r := by
    obtain ⟨L,hl,el,ml⟩ := hr
    have le := shorter (A := [0,d]) (B := L) (by simp; omega) (by
      intro x hx
      apply (ml _).mpr
      simp at hx
      rcases hx with rfl|rfl
      · exact zero_B S
      exact E.step)
    simp at le; omega
  let C := (List.range (q+1)).map (fun i => a+i*d)
  let H := A.map (fun y => e+y)
  have ndC : C.Nodup := map_nd (by apply List.nodup_range)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right dp (Nat.add_left_cancel h))
  have ndH : H.Nodup := map_nd ha (fun _ _ _ _ => Nat.add_left_cancel)
  have pair : ∀ i, i ≤ q → ∃ y, M S y ∧ (a+i*d)+y=e+f := by
    intro i hi
    have eq : i*d+(q+1-i)*d=(q+1)*d := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    exact ⟨_,rr (q+1-i) (by omega),by omega⟩
  have dis : ∀ x, x ∈ C → x ∈ H → False := by
    intro x hc hh
    obtain ⟨i,hi,ex⟩ := List.mem_map.mp hc
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp hh
    have li := List.mem_range.mp hi
    have line : ∀ k, k ≤ q+2 → y=k*d → False := by
      intro k hk ek
      have lt : i < k := Nat.lt_of_mul_lt_mul_right (show i*d<k*d by omega)
      have hstep := rr (k-i-1) (by omega)
      have eq : (k-i-1)*d+d+i*d=k*d := by
        rw [← Nat.succ_mul,← Nat.add_mul,show (k-i-1).succ+i=k by omega]
      exact block.before _ hstep (by omega)
    rcases (E.generators (by omega : 1≤q+2)).mp ((ma y).mp hy) with hb|⟨k,_,hk,ek⟩
    · obtain ⟨z,hz,ez⟩ := pair i (by omega)
      have := E.last_step hz hb (by omega)
      exact line 1 (by omega) (by rw [Nat.one_mul]; omega)
    exact line _ (by omega) ek
  have inc : ∀ x, x ∈ C++H → x ∈ G := by
    intro x hx
    apply (hg.2 _).mpr
    rcases List.mem_append.mp hx with hc|hh
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      have li := List.mem_range.mp hi
      obtain ⟨y,hy,ey⟩ := pair i (by omega)
      exact E.paired_atom (block.run _ (by omega)) hy ey
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
    have hm := (ma _).mp hu
    have mem : M S (e+u) := by
      rcases (E.generators (by omega : 1≤q+2)).mp hm with hb|⟨k,_,hk,rfl⟩
      · exact E.into (power_of_sum (pad (.cons hb .nil) (by omega)))
      exact rr k (by omega)
    refine ⟨mem,?_⟩
    intro y z hy hz he
    obtain ⟨w,hw,ew⟩ := E.two hy hz
    exact ((E.base_iff (by omega : 1≤q+2)).mp hm).2 (by rwa [show u=w by omega])
  have le := shorter (nd_append ndC ndH dis) inc
  simp only [C,H,List.length_append,List.length_map,List.length_range] at le
  omega
end TraceIndex
