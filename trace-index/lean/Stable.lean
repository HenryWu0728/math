import Unique
namespace TraceIndex
variable {S : Semigroup} {q g a d b n i j k h t x y z p r : Nat}

/-- Equality with the union of all powers, for the first time. -/
def FirstStable (S : Semigroup) (r : Nat) :=
  ∀ j, (∀ x, (∃ k, Power S k x) ↔ Power S j x) ↔ r ≤ j

theorem base_exists (hx : Power S j x) :
    ∃ u v, Minimal S j u ∧ S.H v ∧ x=u+v := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : ∃ y v, Power S j y ∧ M S v ∧ x=y+v
    · obtain ⟨y,v,hy,hv,he⟩ := hh
      have := hv.2
      obtain ⟨u,t,hu,ht,ee⟩ := ih y (by omega) hy
      exact ⟨_,_,hu,S.add ht hv.1,by omega⟩
    exact ⟨x,0,⟨hx,hh⟩,S.zero,rfl⟩

theorem power_mono (hj : i ≤ j) (hx : Power S i x) : Power S j x := by
  obtain ⟨t,h,ht,hh,he⟩ := hx
  exact ⟨_,_,pad ht hj,hh,he⟩

theorem stable_test
    (late : ∀ j, r ≤ j → ∀ x, Minimal S j x → Power S r x)
    (new : Minimal S r z) (absent : ¬ Minimal S (r-1) z) : FirstStable S r := by
  intro j
  constructor
  · intro h
    by_cases hj : r ≤ j
    · exact hj
    have hz := power_mono (show j ≤ r-1 by omega) ((h z).mp ⟨r,new.1⟩)
    exact False.elim (absent ⟨hz,fun ⟨u,v,hu,hv,he⟩ =>
      new.2 ⟨u,v,power_mono (Nat.sub_le _ _) hu,hv,he⟩⟩)
  intro h x
  refine ⟨?_,fun hx => ⟨_,hx⟩⟩
  rintro ⟨k,hk⟩
  have hi := power_mono (Nat.le_add_right k r) hk
  obtain ⟨u,v,hu,hv,he⟩ := base_exists hi
  rw [he]
  exact power_mono h (power_add (late _ (by omega) _ hu) hv)

def GapTo (S : Semigroup) (d r : Nat) :=
  ∀ k, 1 ≤ k → k ≤ r → ¬ S.H (k*d)

theorem line_free (hg : GapTo S d r) (hi : i ≤ r)
    (hh : M S h) (he : i*d=k*d+h) : False := by
  have := hh.2
  have lt := Nat.lt_of_mul_lt_mul_right (show k*d<i*d by omega)
  exact hg (i-k) (by omega) (by omega) (by rw [sub_times,show i*d-k*d=h by omega]; exact hh.1)

def Expand (S : Semigroup) (j : Nat) (P : Nat → Prop) :=
  ∀ t, SumB S j t → ∃ u h, P u ∧ S.H h ∧ t=u+h

theorem min_test {P : Nat → Prop} (e : Expand S j P)
    (mem : ∀ y, P y → Power S j y) :
    Minimal S j x ↔ P x ∧ ¬ ∃ y h, P y ∧ M S h ∧ x=y+h := by
  constructor
  · rintro ⟨⟨t,h,ht,hh,he⟩,hn⟩
    obtain ⟨u,v,hu,hv,ee⟩ := e t ht
    have eq : x=u := by
      by_cases hz : v+h=0
      · omega
      exact False.elim (hn ⟨u,v+h,mem u hu,⟨S.add hv hh,by omega⟩,by omega⟩)
    exact ⟨eq.symm ▸ hu,fun ⟨y,l,hy,hl,ey⟩ => hn ⟨y,l,mem y hy,hl,ey⟩⟩
  rintro ⟨hx,hn⟩
  refine ⟨mem _ hx,?_⟩
  rintro ⟨y,l,⟨t,h,ht,hh,he⟩,hl,ey⟩
  obtain ⟨u,v,hu,hv,ee⟩ := e t ht
  have := hl.2
  exact hn ⟨u,v+h+l,hu,⟨S.add (S.add hv hh) hl.1,by omega⟩,by omega⟩

theorem line_power (hd : B S d) (hi : i ≤ j) : Power S j (i*d) :=
  power_of_sum (pad (repeatStep hd i) hi)

theorem line_cut (dp : 0<d) (stop : S.H ((r+1)*d)) (hi : r < i) (hij : i ≤ j) :
    ∃ y h, Line d j y ∧ M S h ∧ i*d=y+h := by
  have hp := Nat.mul_pos (show 0 < r+1 by omega) dp
  exact ⟨_,_,⟨i-(r+1),by omega,rfl⟩,⟨stop,hp⟩,by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : r+1 ≤ i)]⟩

theorem binary_all (dp : 0<d) (two : Two S d) (pos : 1 ≤ r)
    (hg : GapTo S d r) (stop : S.H ((r+1)*d)) :
    FirstStable S r ∧ ∀ j x, Minimal S j x ↔ Line d (min j r) x := by
  have hd := (two _).mpr (.inr rfl)
  have all : ∀ j x, Minimal S j x ↔ Line d (min j r) x := by
    intro j x
    have exp : Expand S j (Line d j) :=
      fun t ht => ⟨t,0,binary_sums two ht,S.zero,rfl⟩
    have mem : ∀ y, Line d j y → Power S j y := by
      rintro _ ⟨i,hi,rfl⟩
      exact line_power hd hi
    rw [min_test exp mem]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hn⟩
      have ir : i ≤ r := Nat.le_of_not_gt (fun h => hn (line_cut dp stop h hi))
      exact ⟨i,by omega,rfl⟩
    rintro ⟨i,hi,rfl⟩
    refine ⟨⟨i,by omega,rfl⟩,?_⟩
    rintro ⟨y,h,⟨k,_,rfl⟩,hh,he⟩
    exact line_free hg (by omega : i ≤ r) hh he
  refine ⟨stable_test ?_ ((all r (r*d)).mpr ⟨r,by omega,rfl⟩) ?_,all⟩
  · intro j hj x hx
    obtain ⟨i,hi,rfl⟩ := (all j x).mp hx
    exact line_power hd (by omega)
  intro hx
  obtain ⟨i,hi,he⟩ := (all _ _).mp hx
  have := Nat.eq_of_mul_eq_mul_right dp he
  omega

theorem plus_gaps (r : Plus S q a d b p) : GapTo S d (a-1) := by
  intro k hk ha h
  have gap := (plus_membership r (show k<a by omega) (l := 0)).mp
    (by simpa using h)
  simp [cap] at gap; omega

theorem row_D_powers (r : Plus S q a d b p) (big : p*q+1<a) (two : Two S d) :
    FirstStable S (a-1) ∧ ∀ j x, Minimal S j x ↔ Line d (min j (a-1)) x := by
  apply binary_all r.dPos two (by omega) (plus_gaps r)
  rw [Nat.sub_add_cancel r.aPos,Nat.mul_comm]
  exact multiples (((r.layout _).mpr (.inl ⟨0,by omega,by simp⟩)).1.1) d


theorem minus_small (r : Minus S q a d b n) (hk : 1 ≤ k) (ka : k < a) :
    S.H (k*d) ↔ a-k ≤ d/n := by
  have hn := r.pos
  have h := minus_membership r ka (l := 0)
  rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.zero_add] at h
  rw [h,Nat.le_div_iff_mul_le hn]
  omega

theorem row_A_powers (r : Minus S q a d b n) (two : Two S d)
    (hb : n<b) :
    FirstStable S (a-1-d/n) ∧ ∀ j x, Minimal S j x ↔ Line d (min j (a-1-d/n)) x := by
  have hn := r.pos
  have eq := r.eq
  have hlt : d/n+1<a := by
    by_cases h : a ≤ d/n+1
    · have le := Nat.mul_le_mul_right n h
      have le' := (Nat.le_div_iff_mul_le hn).mp (Nat.le_refl (d/n))
      rw [Nat.succ_mul,Nat.mul_comm a n] at le
      omega
    omega
  have hnz := Nat.zero_le (d/n)
  apply binary_all r.dPos two (by omega)
  · intro k hk kl
    rw [minus_small r hk (by omega)]
    omega
  by_cases hz : d/n=0
  · rw [hz, Nat.sub_zero,Nat.sub_add_cancel r.aPos,Nat.mul_comm]
    exact multiples r.aMem.1 d
  rw [minus_small r (by omega) (by omega)]
  omega

theorem late_stability {E : Nat → Nat → Prop} (pos : 2 ≤ r) (dp : 0<d)
    (hd : B S d)
    (all : ∀ j x, 1 ≤ j → (Minimal S j x ↔ Line d (min j r) x ∨ E j x))
    (late : ∀ j x, r ≤ j → E j x → E r x)
    (miss : ¬ E (r-1) (r*d)) : FirstStable S r := by
  refine stable_test ?_ ((all r (r*d) (by omega)).mpr (.inl ⟨r,by omega,rfl⟩)) ?_
  · intro j hj x hx
    rcases (all j x (by omega)).mp hx with ⟨i,hi,rfl⟩ | he
    · exact line_power hd (by omega)
    exact ((all r _ (by omega)).mpr (.inr (late _ _ hj he))).1
  intro hx
  rcases (all _ _ (by omega)).mp hx with ⟨i,hi,he⟩|h
  · have := Nat.eq_of_mul_eq_mul_right dp he
    omega
  exact miss h

end TraceIndex
