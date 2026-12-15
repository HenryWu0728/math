import Intervals
namespace TraceIndex
variable {S : Semigroup} {P : Nat → Prop} {e x y z g q i j n : Nat}
  {A G : List Nat}

def Bottom (P : Nat → Prop) (e x : Nat) :=
  P x ∧ ¬ ∃ y, P y ∧ x=y+e

theorem map_nd {f : Nat → Nat} (ha : A.Nodup)
    (inj : ∀ x, x ∈ A → ∀ y, y ∈ A → f x=f y → x=y) : (A.map f).Nodup := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp ha
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hxs (fun u hu v hv => inj u (.tail _ hu) v (.tail _ hv))⟩
    intro hh
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hh
    exact hx ((inj y (.tail _ hy) x (.head _) he) ▸ hy)

theorem nd_append (ha : A.Nodup) (hg : G.Nodup)
    (dis : ∀ x, x ∈ A → x ∈ G → False) : (A++G).Nodup := by
  induction A with
  | nil => exact hg
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp ha
    apply List.nodup_cons.mpr
    exact ⟨fun h => (List.mem_append.mp h).elim hx (dis x (.head _)),
      ih hxs (fun _ h => dis _ (.tail _ h))⟩

theorem bottom_inj (up : ∀ t, P t → P (t+e))
    (hx : Bottom P e x) (hy : Bottom P e y) (he : x%e=y%e) : x=y := by
  have aux : ∀ u v, Bottom P e u → P v → u%e=v%e → u ≤ v := by
    intro u v hu hv eq
    have keep : ∀ k, P (v+e*k) := by
      intro k
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact up _ ih
    by_cases le : u/e ≤ v/e
    · have hm := Nat.mul_le_mul_left e le
      have := Nat.mod_add_div u e
      have := Nat.mod_add_div v e
      omega
    let k := u/e-v/e-1
    have em : e*(u/e)=e*(v/e)+e*k+e := by
      rw [← Nat.mul_add,← Nat.mul_succ,show (v/e+k).succ=u/e by unfold k; omega]
    have := Nat.mod_add_div u e
    have := Nat.mod_add_div v e
    exact False.elim (hu.2 ⟨_,keep k,by omega⟩)
  exact Nat.le_antisymm (aux _ _ hx hy.1 he) (aux _ _ hy hx.1 he.symm)

theorem bottom_bound (ep : 0<e) (up : ∀ t, P t → P (t+e))
    (ha : A.Nodup) (inc : ∀ x, x ∈ A → Bottom P e x) : A.length ≤ e := by
  have nd := map_nd (f := fun x => x%e) ha
    (fun x hx y hy => bottom_inj up (inc _ hx) (inc _ hy))
  have h := shorter (B := List.range e) nd (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ ep))
  simpa using h

theorem pf_extend (gap : ¬ S.H z) : ∃ h, S.H h ∧ PF S (z+h) := by
  suffices ∀ n t, S.F ≤ t+n → ¬ S.H t → ∃ h, S.H h ∧ PF S (t+h) from
    this S.F z (by omega) gap
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn ht
    by_cases h : ∃ u, M S u ∧ ¬ S.H (t+u)
    · obtain ⟨u,hu,hg⟩ := h
      have h1 := hu.2
      have h2 : t+u ≤ S.F := Nat.le_of_not_gt (fun gt => hg (S.conductor _ gt))
      obtain ⟨w,hw,hf⟩ := ih (n-1) (by omega) (t+u) (by omega) hg
      exact ⟨_,S.add hu.1 hw,by rwa [← Nat.add_assoc]⟩
    exact ⟨0,S.zero,ht,fun u hu => Classical.byContradiction (fun hh => h ⟨u,hu,hh⟩)⟩

theorem escape_lt (hz : Escape S z) : z < S.F := by
  obtain ⟨hg,x,d,hx,⟨f,hf,ef⟩,he⟩ := hz
  have hle : z ≤ S.F := Nat.le_of_not_gt (fun h => hg (S.conductor _ h))
  by_cases eq : z = S.F
  · exact False.elim (hf.1 (by rw [show f=x by omega]; exact hx.1))
  omega

theorem least_start (he : LeastPos S e) (idx : Index S q) (hq : 1 ≤ q) :
    I S q e := by
  obtain ⟨g,a,w⟩ := witness_exists idx hq
  obtain ⟨u,t,hu,ht,ee⟩ := idx.1 e he.1
  have pos : 0<u := by
    by_cases hz : u=0
    · obtain ⟨_,x,d,hx,hd,ex⟩ := w.first.1
      have hdp : 0<d := by
        by_cases h0 : d=0
        · exact False.elim (w.first.1.1 (by rw [ex,h0,Nat.add_zero]; exact hx.1))
        omega
      have bad := hu.2 d (pad (.cons hd .nil) hq)
      rw [hz,Nat.zero_add] at bad
      exact False.elim (step_gap S hd hdp bad)
    omega
  have := he.2 _ ⟨hu.1,pos⟩
  rwa [show e=u by omega]

theorem shifted_bottom (he : LeastPos S e) (gap : ¬ S.H z)
    (hx : M S x) (hy : M S y) (eq : e+z=x+y) :
    Bottom (M S) e (e+z) ∧ ¬ Atom S (e+z) := by
  have := he.1.2
  refine ⟨⟨⟨by rw [eq]; exact S.add hx.1 hy.1,by omega⟩,?_⟩,
    fun ha => ha.2 _ _ hx hy eq⟩
  rintro ⟨t,ht,et⟩
  exact gap (by rw [show z=t by omega]; exact ht.1)

theorem shifted_escape (he : LeastPos S e) (idx : Index S q) (hq : 2 ≤ q)
    (hz : Escape S z) :
    (Bottom (M S) e (e+z) ∧ ¬ Atom S (e+z)) ∧
    (Bottom (M S) e (e+S.F) ∧ ¬ Atom S (e+S.F)) := by
  have hi := least_start he idx (by omega)
  obtain ⟨gap,x,d,hx,hd,ex⟩ := hz
  have ep := he.1.2
  have xp := hx.2
  obtain ⟨h,hh,hf⟩ := pf_extend gap
  have le := pf_le hf
  have hb : B S (S.F-(z+h)) := ⟨_,hf,by omega⟩
  have h1 := hi.2 d (pad (.cons hd .nil) (by omega))
  have h2 := hi.2 _ (pad (.cons hd (.cons hb .nil)) (by omega))
  exact ⟨shifted_bottom he gap hx ⟨h1,by omega⟩ (by omega),
    shifted_bottom he S.gap ⟨S.add hx.1 hh,by omega⟩ ⟨h2,by omega⟩ (by omega)⟩


/-- The counting argument works for every repetition-free sublist of escapes. -/
theorem escape_bound (he : LeastPos S e) (idx : Index S q) (hq : 2 ≤ q)
    (hg : Atoms S G) (ha : A.Nodup) (inc : ∀ z, z ∈ A → Escape S z) :
    G.length + A.length + 1 ≤ e := by
  obtain ⟨g,h⟩ := first_exists idx
  have W := (shifted_escape he idx hq h.1).2
  let N := A.map (fun z => e+z)
  have nd : N.Nodup := map_nd ha (fun _ _ _ _ => Nat.add_left_cancel)
  have ext : ∀ x, x ∈ N → Bottom (M S) e x ∧ ¬ Atom S x ∧ x < e+S.F := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have hh := (shifted_escape he idx hq (inc _ hz)).1
    have := escape_lt (inc _ hz)
    exact ⟨hh.1,hh.2,by omega⟩
  have pair := nd_append hg.1 nd (fun x hx hy => (ext x hy).2.1 ((hg.2 _).mp hx))
  have all : ((e+S.F)::(G++N)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,pair⟩
    intro hx
    rcases List.mem_append.mp hx with inG|inN
    · exact W.2 ((hg.2 _).mp inG)
    have := (ext _ inN).2.2; omega
  have up : ∀ t, M S t → M S (t+e) := fun t ht =>
    ⟨S.add ht.1 he.1.1,by have := ht.2; omega⟩
  have le := bottom_bound he.1.2 up all (by
    intro x hx
    rcases List.mem_cons.mp hx with h'|h'
    · rw [h']; exact W.1
    rcases List.mem_append.mp h' with hy|hy
    · have hat := (hg.2 _).mp hy
      exact ⟨hat.1,fun ⟨t,ht,ht'⟩ => hat.2 _ _ ht he.1 ht'⟩
    exact (ext _ hy).1)
  simpa [N] using le

theorem multiplicity_bound (he : LeastPos S e) (idx : Index S q) (hq : 2 ≤ q)
    (hg : Atoms S G) : G.length+2 ≤ e := by
  obtain ⟨g,h⟩ := first_exists idx
  exact escape_bound he idx hq hg (A := [g]) (by simp)
    (by intro x hx; simp at hx; subst x; exact h.1)

theorem escape_unique (he : LeastPos S e) (idx : Index S q) (hq : 2 ≤ q)
    (hg : Atoms S G) (small : e=G.length+2) :
    ∃ f, PF S f ∧ Escape S f ∧ ∀ x, Escape S x → x=f := by
  obtain ⟨f,h⟩ := first_exists idx
  have uniq : ∀ x, Escape S x → x=f := by
    intro x hx
    by_cases hh : x=f
    · exact hh
    have le := escape_bound he idx hq hg (A := [x,f]) (by simp [hh])
      (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> first | exact hx | exact h.1)
    simp at le; omega
  refine ⟨f,⟨h.1.1,?_⟩,h.1,uniq⟩
  intro u hu
  obtain ⟨_,x,b,hx,hb,ef⟩ := h.1
  have := hu.2
  exact Classical.byContradiction (fun bad => by
    have ee := uniq (f+u) ⟨bad,x+u,b,⟨S.add hx.1 hu.1,by omega⟩,hb,by omega⟩
    omega)

end TraceIndex
