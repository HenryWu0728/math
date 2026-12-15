import MiddleTrace
namespace TraceIndex
variable {S : Semigroup} {q a b d i j k x y n p : Nat}

theorem residues_complete (pa : 0<a) (co : Nat.gcd a d=1) (x : Nat) :
    ∃ i, i<a ∧ (i*d)%a=x%a := by
  let L := (List.range a).map (fun i => (i*d)%a)
  have nd : L.Nodup := by
    apply map_nd (by apply List.nodup_range)
    intro i hi j hj he
    have eq : (j*d/a)*a+i*d=(i*d/a)*a+j*d := by
      rw [Nat.mul_comm _ a,Nat.mul_comm (i*d/a) a]
      have := Nat.mod_add_div (i*d) a
      have := Nat.mod_add_div (j*d) a
      omega
    exact Nat.le_antisymm (small_index co (List.mem_range.mp hi) eq)
      (small_index co (List.mem_range.mp hj) eq.symm)
  have mem : x%a ∈ L := by
    by_cases h : x%a ∈ L
    · exact h
    have le := shorter (B:=List.range a) (List.nodup_cons.mpr ⟨h,nd⟩) (by
      intro z hz
      apply List.mem_range.mpr
      rcases List.mem_cons.mp hz with rfl|ht
      · exact Nat.mod_lt _ pa
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact Nat.mod_lt _ pa)
    simp only [L,List.length_cons,List.length_map,List.length_range] at le
    omega
  obtain ⟨i,hi,ei⟩ := List.mem_map.mp mem
  exact ⟨i,List.mem_range.mp hi,ei⟩

theorem words_cofinite (hq : 1≤q) (pa : 0<a) (co : Nat.gcd a d=1)
    (hx : a*a+a*d ≤ x) : Words q a d b x := by
  obtain ⟨i,hi,ei⟩ := residues_complete pa co x
  have ex := Nat.mod_add_div x a
  have ey := Nat.mod_add_div (i*d) a
  have le := Nat.mul_le_mul_right d (show i≤a by omega)
  have sub : i*d/a≤x/a := cancel_le
    (by rw [Nat.mul_comm _ a,Nat.mul_comm _ a]; omega) pa
  let l := x/a-i*d/a
  have el : l*a+i*d=x := by
    have h : l*a+a*(i*d/a)=a*(x/a) := by
      rw [Nat.mul_comm l a,← Nat.mul_add,Nat.sub_add_cancel sub]
    omega
  have lb : a≤l := cancel_le (by omega) pa
  have := Nat.mul_le_mul_left l hq
  rw [Nat.mul_one] at this
  exact ⟨l,i,0,by omega,by simpa using el.symm⟩

theorem words_lower (hx : Words q a d b x) (px : 0<x) :
    min a b ≤ x := by
  obtain ⟨l,i,t,hi,eq⟩ := hx
  by_cases h : l=0
  · rw [h,Nat.zero_mul] at hi eq
    rw [show i=0 by omega,Nat.zero_mul] at eq
    have ht : 1≤t := by
      by_cases hz : t=0
      · rw [hz,Nat.zero_mul] at eq; omega
      omega
    have := Nat.mul_le_mul_right b ht
    rw [Nat.one_mul] at this
    omega
  have := Nat.mul_le_mul_right a (show 1≤l by omega)
  rw [Nat.one_mul] at this
  omega

/-- No pre-existing numerical semigroup is required. -/
theorem generated_exists (hq : 1≤q) (ha : 1<a) (hb : 1<b) (co : Nat.gcd a d=1) :
    ∃ S, Generated S q a d b := by
  let c := a*a+a*d
  have hc : 1<c := by
    have := Nat.mul_le_mul_right a (show 1≤a by omega)
    rw [Nat.one_mul] at this
    unfold c; omega
  have gap : ¬ Words q a d b 1 := by
    intro h
    have := words_lower h (by omega)
    omega
  obtain ⟨n,hn,hmin⟩ := least (P := fun n => ¬ Words q a d b (c-n)) (x:=c-1)
    (by dsimp only; rwa [show c-(c-1)=1 by omega])
  have top : ∀ t, c-n<t → Words q a d b t := by
    intro t ht
    by_cases h : c≤t
    · exact words_cofinite hq (by omega) co h
    apply Classical.byContradiction
    intro bad
    have := hmin (c-t) (by rwa [show c-(c-t)=t by omega])
    omega
  exact ⟨⟨Words q a d b,⟨0,0,0,by simp,by simp⟩,fun {_ _} => words_add,c-n,hn,top⟩,fun _ => Iff.rfl⟩


theorem family_exists (hq : 2≤q) (dp : 0<d) (co : Nat.gcd a d=1)
    (par : Parameters q a d b) : ∃ S, Family S q a d b := by
  have sizes : 1<a ∧ 1<b := by
    cases par with
    | @A n h s hn hh hs eb he ea =>
      have le := Nat.mul_le_mul_left n (show s+1+1 ≤ a by omega)
      rw [Nat.mul_succ] at le
      omega
    | @B n h hn hh eb he ea =>
      have le := Nat.mul_le_mul_left n (show 2 ≤ a by omega)
      rw [Nat.mul_two] at le
      omega
    | C hp eb ea | D hp _ eb ea =>
      have := Nat.mul_le_mul_right a hp
      omega
  obtain ⟨S,gen⟩ := generated_exists (by omega : 1≤q) sizes.1 sizes.2 co
  exact ⟨S,dp,co,par,gen⟩

theorem same_generated {T : Semigroup} (hs : Generated S q a d b)
    (ht : Generated T q a d b) : S=T := by
  have h : S.H=T.H := funext (fun x => propext ((hs x).trans (ht x).symm))
  have he : S.F=T.F := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun lt => S.gap (by rw [h]; exact T.conductor _ lt))
    exact Nat.le_of_not_gt (fun lt => T.gap (by rw [← h]; exact S.conductor _ lt))
  cases S; cases T; simp only at h he; cases h; cases he; rfl

theorem family_unique (hq : 2≤q) (dp : 0<d) (co : Nat.gcd a d=1)
    (par : Parameters q a d b) :
    ∃ S, Family S q a d b ∧ ∀ T, Family T q a d b → T=S := by
  obtain ⟨S,f⟩ := family_exists hq dp co par
  exact ⟨S,f,fun _ k => same_generated k.generated f.generated⟩

end TraceIndex
