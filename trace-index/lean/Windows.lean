import PowerLaw
namespace TraceIndex
variable {S : Semigroup} {q a b d p i j k x y z h t u l w : Nat}

/-- A window with no extension in either direction, of length w+1. -/
structure Block (S : Semigroup) (d w y : Nat) : Prop where
  run : Run S d w y
  before : ∀ x, M S x → y ≠ x+d
  after : ¬ M S (y+(w+1)*d)

def Forever (S : Semigroup) (d x : Nat) := ∀ i, M S (x+i*d)

theorem forever_trace (s : Simple S d) (pos : 1 ≤ j)
    (hf : Forever S d x) : T S j x :=
  (trace_runs s pos).mpr ⟨x,0,fun i _ => hf i,by omega,by simp⟩

theorem block_iff (s : Simple S d) (pos : 1 ≤ j)
    (B : Block S d w y) (hi : i ≤ w) : T S j (y+i*d) ↔ j ≤ w := by
  rw [trace_runs s pos]
  constructor
  · rintro ⟨z,k,hz,hk,he⟩
    have left : k ≤ i := by
      by_cases hl : i<k
      · have e : k*d = (k-i-1)*d+d+i*d := by
          rw [← Nat.succ_mul,← Nat.add_mul, show (k-i-1).succ+i=k by omega]
        exact False.elim (B.before _ (hz (k-i-1) (by omega)) (by omega))
      omega
    by_cases h : w < j
    · let t := w+1-i+k
      have et : t*d+i*d=(w+1)*d+k*d := by
        rw [← Nat.add_mul,← Nat.add_mul,show t+i=w+1+k by unfold t; omega]
      exact False.elim (B.after (by rw [show y+(w+1)*d=z+t*d by omega]
                                    exact hz t (by unfold t; omega)))
    omega
  intro le
  let t := min i (w-j)
  have ti : t ≤ i := Nat.min_le_left _ _
  refine ⟨y+t*d,i-t,?_,by unfold t; omega,?_⟩
  · intro k hk
    rw [Nat.add_assoc,← Nat.add_mul]
    exact B.run (t+k) (by unfold t; omega)
  rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le ti]

theorem plus_forever (r : Plus S q a d b p) (hl : 0<l)
    (big : a-1 ≤ cap q p l) (i : Nat) : Forever S d (l*a+i*d) := by
  have pa := r.aPos
  have hm := Nat.mul_pos hl pa
  intro t
  refine ⟨?_,by omega⟩
  rw [Nat.add_assoc,← Nat.add_mul]
  suffices ∀ k, S.H (l*a+k*d) from this _
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases lt : k<a
    · exact plus_realize r (by omega)
    have ha := ((r.layout a).mpr (.inl ⟨0,by omega,by simp⟩)).1.1
    have hh := S.add (ih (k-a) (by omega)) (multiples ha d)
    rw [Nat.mul_comm d a,Nat.add_assoc,← Nat.add_mul,
      Nat.sub_add_cancel (by omega : a ≤ k)] at hh
    exact hh

theorem plus_block (r : Plus S q a d b p) (hl : 0<l)
    (small : cap q p l < a-1) : Block S d (cap q p l) (l*a) := by
  have hp := r.pos
  have pa := r.aPos
  have hm := Nat.mul_pos hl pa
  refine ⟨fun i hi => ⟨plus_realize r hi,by omega⟩,?_,?_⟩
  · intro x hx he
    obtain ⟨m,i,hi,ex⟩ := plus_coords r hx.1
    have ml : m ≤ l := cancel_le (by omega) pa
    have lt : i ≤ cap q p l := Nat.le_trans hi (cap_mono (by omega) ml)
    have neg := small_index r.co (show i+1<a by omega) (l := m) (m := l) (j := 0)
      (by rw [Nat.succ_mul,Nat.zero_mul]; omega)
    omega
  intro h
  have := (plus_membership r (show cap q p l+1<a by omega)).mp h.1
  omega

/-- Theorem 4.2(ii), pointwise version of (7). -/
theorem plus_trace (r : Plus S q a d b p) (s : Simple S d) (pos : 1 ≤ j) :
    (M S x ∧ ¬ T S j x) ↔
      ∃ l i, 0 < l ∧ cap q p l < a-1 ∧ cap q p l < j ∧
        i ≤ cap q p l ∧ x=l*a+i*d := by
  constructor
  · rintro ⟨hx,hn⟩
    obtain ⟨l,i,hi,he⟩ := plus_coords r hx.1
    have hl : 0<l := by
      by_cases hz : l=0
      · subst l; simp [cap] at hi
        rw [hi] at he; simp at he; have := hx.2; omega
      omega
    subst x
    by_cases h : cap q p l < a-1
    · have := (block_iff s pos (plus_block r hl h) hi).mpr
      exact ⟨l,i,hl,h,by exact Nat.lt_of_not_ge (fun hh => hn (this hh)),hi,rfl⟩
    exact False.elim (hn (forever_trace s pos (plus_forever r hl (by omega) i)))
  rintro ⟨l,i,hl,h,lt,hi,rfl⟩
  have B := plus_block r hl h
  exact ⟨B.run i hi,fun hh => Nat.not_le_of_gt lt ((block_iff s pos B hi).mp hh)⟩

end TraceIndex
