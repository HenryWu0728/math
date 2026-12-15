import StrictBound
namespace TraceIndex
variable {S : Semigroup} {q e a b d f g x i j t y : Nat}

def Stage (S : Semigroup) (q i x : Nat) :=
  ∃ u v, I S q u ∧ SumB S i v ∧ x=u+v

def BasisAt (S : Semigroup) (q i x : Nat) := Stage S q i x ∧ ¬ Deep S x

theorem stage_mono (le : i≤j) (hx : Stage S q i x) : Stage S q j x := by
  obtain ⟨u,v,hu,hv,ex⟩ := hx
  exact ⟨_,_,hu,pad hv le,ex⟩

theorem stage_inside (s : Simple S d) (hq : 1≤q) (hi : i≤q) (hx : Stage S q i x) :
    M S x := by
  obtain ⟨u,v,hu,hv,ex⟩ := hx
  have h0 := ((run_iff s hq).mp hu 0 (by omega)).2
  rw [Nat.zero_mul] at h0
  exact ⟨by rw [ex]; exact hu.2 _ (pad hv hi),by omega⟩

theorem stage_extended (s : Simple S d) (hq : 1≤q) (hx : Stage S q i x) :
    Extended S x := by
  obtain ⟨u,v,hu,hv,ex⟩ := hx
  have h0 := (run_iff s hq).mp hu 0 (by omega)
  simp only [Nat.zero_mul,Nat.add_zero] at h0
  exact ⟨_,_,h0,⟨_,power_of_sum hv⟩,ex⟩

theorem stage_point (h : I S q a) (hd : B S d) (le : j≤i) :
    Stage S q i (a+j*d) := ⟨_,_,h,pad (repeatStep hd j) le,rfl⟩

theorem first_appearance (w : Witness S q g a) (hd : B S d)
    (last : g=a+(q+1)*d) (hj : j≤q+1) :
    BasisAt S q i (a+j*d) ↔ j≤i := by
  have layer : Layer S q g a j (a+j*d) := by
    refine ⟨_,_,repeatStep hd j,repeatStep hd (q+1-j),rfl,?_⟩
    rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hj,last]
  constructor
  · rintro ⟨⟨u,v,hu,hv,eq⟩,_⟩
    exact Nat.le_of_not_gt (fun h => no_shortcut w layer h hu hv eq hj)
  intro le
  exact ⟨stage_point w.start hd le,layer_survives w layer⟩

theorem extended_add (hx : Extended S x) (hy : Over S y) : Extended S (x+y) := by
  obtain ⟨u,v,hu,hv,ex⟩ := hx
  exact ⟨_,_,hu,over_add hv hy,by omega⟩

theorem Edge.deep (E : Edge S q e f d) :
    Deep S x ↔ ∃ u v, M S u ∧ M S v ∧ x=u+v := by
  constructor
  · rintro ⟨u,v,n,t,hu,hv,ht,ex⟩
    obtain ⟨w,hw,ew⟩ := E.two hu hv
    have hj := extended_add hw (show Over S t from ⟨_,power_of_sum ht⟩)
    have hq := E.positive
    have h0 := E.least.1
    have he := h0.2
    obtain ⟨z,hz,ez⟩ := E.diff
    have start := least_start E.least E.index (by omega)
    rcases E.extended.mp hj with hm|hf|hF
    · exact ⟨_,_,h0,hm,by omega⟩
    · exact ⟨_,_,hz,⟨start.2 d (pad (.cons E.step .nil) (by omega)),by omega⟩,by omega⟩
    have := E.last
    exact ⟨_,_,hz,⟨start.2 _ (pad (.cons E.step (.cons E.step .nil)) hq),by omega⟩,by omega⟩
  rintro ⟨u,v,hu,hv,ex⟩
  exact ⟨u,v,0,0,hu,hv,.nil,ex⟩

theorem Edge.stage (E : Edge S q e f d) (ha : Block S d q a) (ef : f=a+(q+1)*d) :
    BasisAt S q i x ↔
      (Atom S x ∧ ¬ InAP a d (q+1) x) ∨
      ∃ j, j≤min i (q+2) ∧ x=a+j*d := by
  have hq := E.positive
  have hi := (run_iff E.simple (by omega : 1≤q)).mpr ha.run
  have w : Witness S q f a :=
    ⟨⟨E.escape,fun t ht => by rw [E.unique _ ht]; exact Nat.le_refl _⟩,hi,
      by simpa using (ha.run 0 (by omega)).2,_,repeatStep E.step (q+1),ef⟩
  have last := E.last
  have last' : S.F=a+(q+2)*d := by rw [Nat.succ_mul (q+1)]; omega
  have final : BasisAt S q i S.F ↔ q+2≤i := by
    constructor
    · rintro ⟨hs,_⟩
      by_cases low : i≤q+1
      · obtain ⟨u,v,hu,hv,ex⟩ := stage_mono low hs
        cases hv with
        | @cons _ t b hb ht =>
          have hm := stage_inside E.simple (by omega : 1≤q) (Nat.le_refl q)
            (x:=u+t) ⟨u,t,hu,ht,rfl⟩
          rcases E.shift hm hb with h|h
          · exact False.elim (S.gap (by rw [show S.F=u+t+b by omega]; exact h.1))
          have := E.dp
          omega
      omega
    intro le
    refine ⟨by rw [last']; exact stage_point hi E.step le,?_⟩
    intro deep
    obtain ⟨_,_,hu,hv,he⟩ := E.deep.mp deep
    exact S.gap (by rw [he]; exact S.add hu.1 hv.1)
  constructor
  · rintro ⟨hs,hn⟩
    rcases E.extended.mp (stage_extended E.simple (by omega : 1≤q) hs) with hm|he|he
    · by_cases mem : InAP a d (q+1) x
      · obtain ⟨j,hj,rfl⟩ := mem
        have := (first_appearance w E.step ef (by omega : j≤q+1)).mp ⟨hs,hn⟩
        exact .inr ⟨j,by omega,rfl⟩
      exact .inl ⟨⟨hm,fun u v hu hv he => hn (E.deep.mpr ⟨u,v,hu,hv,he⟩)⟩,mem⟩
    · rw [he,ef] at hs hn
      have := (first_appearance w E.step ef (Nat.le_refl _)).mp ⟨hs,hn⟩
      exact .inr ⟨q+1,by omega,by omega⟩
    subst x
    have := final.mp ⟨hs,hn⟩
    exact .inr ⟨q+2,by omega,last'⟩
  rintro (⟨hat,off⟩ | ⟨j,hj,rfl⟩)
  · rcases E.forever_or_end hat.1 q with run|⟨k,hk,ek⟩
    · refine ⟨⟨x,0,(run_iff E.simple (by omega : 1≤q)).mpr run,pad .nil (by omega),rfl⟩,?_⟩
      intro deep
      obtain ⟨u,v,hu,hv,ex⟩ := E.deep.mp deep
      exact hat.2 u v hu hv ex
    have eq : (q+1)*d=(q-k)*d+(k+1)*d := by rw [← Nat.add_mul,show q-k+(k+1)=q+1 by omega]
    exact False.elim (off ⟨q-k,by omega,by omega⟩)
  by_cases h : j≤q+1
  · exact (first_appearance w E.step ef h).mpr (by omega)
  rw [show j=q+2 by omega,← last']
  exact final.mpr (by omega)
end TraceIndex
