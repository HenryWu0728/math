import TraceBasis
namespace TraceIndex
variable {S : Semigroup} {q e a b d f g x i j w u v : Nat} {G : List Nat}
    {P Q R : Nat → Prop}

theorem count_union (hp : Count P u) (hq : Count Q v)
    (dis : ∀ t, P t → Q t → False)
    (eq : ∀ t, R t ↔ P t ∨ Q t) : Count R (u+v) := by
  obtain ⟨A,ha,ea,ma⟩ := hp
  obtain ⟨B,hb,eb,mb⟩ := hq
  refine ⟨A++B,nd_append ha hb (fun t ht kt => dis _ ((ma _).mp ht) ((mb _).mp kt)),
    by rw [List.length_append,ea,eb],?_⟩
  intro t
  rw [List.mem_append,ma,mb,eq]

theorem count_diff (hp : Count P u) (hq : Count Q v)
    (sub : ∀ x, Q x → P x) : Count (fun x => P x ∧ ¬ Q x) (u-v) := by
  obtain ⟨A,ha,ea,ma⟩ := hp
  letI : DecidablePred Q := fun _ => Classical.propDecidable _
  let L := A.filter (fun x => decide (¬ Q x))
  have left : Count (fun x => P x ∧ ¬ Q x) L.length :=
    ⟨L,ha.filter _,rfl,fun t => by simp [L,ma]⟩
  have ct : Count P (L.length+v) := count_union left hq (fun _ h => h.2)
    (fun t => ⟨fun ht => if h : Q t then .inr h else .inl ⟨ht,h⟩,
      fun h => h.elim And.left (sub t)⟩)
  have h := count_unique ct (show Count P u from ⟨A,ha,ea,ma⟩)
  rwa [show u-v=L.length by omega]

theorem count_ap (a n : Nat) (dp : 0<d) : Count (InAP a d n) n := by
  let A := (List.range n).map (fun k => a+k*d)
  have nd : A.Nodup := map_nd (by apply List.nodup_range)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right dp (Nat.add_left_cancel h))
  refine ⟨A,nd,by simp [A],?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    exact ⟨_,List.mem_range.mp hk,rfl⟩
  rintro ⟨k,hk,rfl⟩
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩

theorem single_count (b : Nat) (hu : u≤1) : Count (fun x => u=1 ∧ x=b) u := by
  by_cases h : u=1
  · subst u; exact ⟨[b],by simp,rfl,by simp⟩
  rw [show u=0 by omega]
  exact ⟨[],by simp,rfl,by simp⟩

theorem Width.count (hw : Width S q a b d w u) (dp : 0<d) (hu : u≤1) (i : Nat) :
    Count (BasisAt S q i) (min (i+1) w+u) := by
  have off : ∀ t, InAP a d (min (i+1) w) t → t≠b := by
    rintro _ ⟨j,hj,rfl⟩
    exact hw.1 j (by omega)
  apply count_union (count_ap a _ dp) (single_count b hu) (fun _ h k => off _ h k.2)
  intro t
  rw [hw.2,or_comm]
  exact or_congr ⟨And.left,fun h => ⟨h,off t h⟩⟩ Iff.rfl

theorem Edge.stage_count (E : Edge S q e f d) (hg : Atoms S G) (i : Nat) :
    Count (BasisAt S q i) (G.length-q+min i (q+2)) := by
  obtain ⟨a,ha,ef⟩ := E.finite_block
  have hq := E.positive
  have w : Witness S q f a :=
    ⟨⟨E.escape,fun t ht => by rw [E.unique _ ht]; exact Nat.le_refl _⟩,
      (run_iff E.simple (by omega : 1≤q)).mpr ha.run,
      by simpa using (ha.run 0 (by omega)).2,_,repeatStep E.step (q+1),ef⟩
  have sub : ∀ t, InAP a d (q+1) t → Atom S t := by
    rintro _ ⟨j,hj,rfl⟩
    have nd := ((first_appearance (i:=j) w E.step ef (by omega : j≤q+1)).mpr (by omega)).2
    exact removed (ha.run j (by omega)) E.simple (j:=0) (by simpa using nd)
  have cg : Count (Atom S) G.length := ⟨G,hg.1,rfl,hg.2⟩
  have c := count_diff cg (count_ap _ _ E.dp) sub
  have le : q+1≤G.length := by
    obtain ⟨L,hL,eL,mL⟩ := count_ap a (q+1) E.dp
    have := shorter hL (fun x hx => (hg.2 _).mpr (sub x ((mL _).mp hx)))
    omega
  rw [show G.length-q+min i (q+2)=G.length-(q+1)+(min i (q+2)+1) by omega]
  apply count_union c (count_ap a _ E.dp)
  · rintro t ⟨hat,hne⟩ ⟨j,hj,rfl⟩
    by_cases h : j≤q
    · exact hne ⟨j,by omega,rfl⟩
    have hm := hat.1.1
    by_cases h' : j=q+1
    · rw [h',← ef] at hm; exact E.pf.1 hm
    rw [show j=q+2 by omega,Nat.succ_mul (q+1),← Nat.add_assoc,← ef,← E.last] at hm
    exact S.gap hm
  intro t
  rw [E.stage ha ef]
  simp only [InAP,Nat.lt_succ_iff]

end TraceIndex
