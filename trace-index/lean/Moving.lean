import Stable
namespace TraceIndex
variable {S : Semigroup} {q a b d p i j k x y z h t : Nat}

theorem moving_diff (r : Plus S q a d b p) (ht : t=(p-1)*q+2)
    (ea : a=2*t) (ez : z=(p-1)*a+t*d) (hj : 1 ≤ j) (small : j ≤ t) (hi : i ≤ j)
    (hh : S.H h) (e : z+(j-1)*d=i*d+h) : False := by
  let u := t+(j-1)-i
  have lo : (p-1)*q < u := by unfold u; omega
  have lt : u < a := by unfold u; omega
  have eu : u*d+i*d=t*d+(j-1)*d := by
    rw [← Nat.add_mul,show u+i=t+(j-1) by unfold u; omega,Nat.add_mul]
  rw [show h=(p-1)*a+u*d by omega,plus_membership r lt,cap,
    Nat.div_eq_of_lt (by have := r.pos; omega : p-1<p)] at hh
  omega

theorem moving_late (r : Plus S q a d b p) (ea : a=2*t)
    (ez : z=(p-1)*a+t*d) (large : t < j) :
    ∃ i h, i ≤ j ∧ M S h ∧ z+(j-1)*d=i*d+h := by
  have ma := ((r.layout _).mpr (.inl ⟨0,by omega,show a=a+0*d by simp⟩)).1
  have hp := Nat.mul_pos (show 0<p-1+d by have := r.dPos; omega) ma.2
  refine ⟨j-1-t,_,by omega,⟨multiples ma.1 _,hp⟩,?_⟩
  have eq : (j-1-t)*d+2*(t*d) = t*d+(j-1)*d := by
    have h : (j-1-t)*d+t*d=(j-1)*d := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : t ≤ j-1)]
    omega
  rw [Nat.add_mul (p-1),Nat.mul_comm d a,show a*d=2*(t*d) by rw [ea,Nat.mul_assoc]]
  omega

theorem moving_all (r : Plus S q a d b p) (hq : 2 ≤ q)
    (ht : t=(p-1)*q+2) (ea : a=2*t) (ez : z=(p-1)*a+t*d)
    (hz : Three S d z) (dz : d < z)
    (mix : S.H (z+z)) (pair : ∃ y, S.H y ∧ z=2*d+y) :
    FirstStable S (a-1) ∧ ∀ j x, 1 ≤ j →
      (Minimal S j x ↔ Line d (min j (a-1)) x ∨ (j ≤ t ∧ x=z+(j-1)*d)) := by
  have hd := (hz d).mpr (.inr (.inl rfl))
  have dp := r.dPos
  have stop : S.H ((a-1+1)*d) := by
    rw [Nat.sub_add_cancel r.aPos,Nat.mul_comm]
    exact multiples (((r.layout _).mpr (.inl ⟨0,by omega,by simp⟩)).1.1) d
  have th := Nat.mul_le_mul_right q (show 1 ≤ p-1 by have := r.pos; omega)
  rw [Nat.one_mul] at th
  have all : ∀ j x, 1 ≤ j →
      (Minimal S j x ↔ Line d (min j (a-1)) x ∨ (j ≤ t ∧ x=z+(j-1)*d)) := by
    intro j x hj
    let P := fun y => Line d j y ∨ (0 < j ∧ y=z+(j-1)*d)
    have exp : Expand S j P := fun _ hh => moving_reduce hz mix pair hh
    have mem : ∀ y, P y → Power S j y := by
      rintro y (⟨i,hi,rfl⟩ | ⟨_,rfl⟩)
      · exact line_power hd hi
      exact power_of_sum (pad (.cons ((hz _).mpr (.inr (.inr rfl)))
        (repeatStep hd (j-1))) (by omega))
    rw [min_test exp mem]
    constructor
    · rintro ⟨hu,hn⟩
      rcases hu with ⟨i,hi,rfl⟩|⟨_,rfl⟩
      · by_cases h : i ≤ a-1
        · exact .inl ⟨i,by omega,rfl⟩
        obtain ⟨y,h',hy,hh,he⟩ := line_cut dp stop (Nat.lt_of_not_ge h) hi
        exact False.elim (hn ⟨_,_,.inl hy,hh,he⟩)
      by_cases h : j ≤ t
      · exact .inr ⟨h,rfl⟩
      obtain ⟨i,h,hi,hh,he⟩ := moving_late r ea ez (Nat.lt_of_not_ge h)
      exact False.elim (hn ⟨_,_,.inl ⟨i,hi,rfl⟩,hh,he⟩)
    rintro (⟨i,hi,rfl⟩|⟨small,rfl⟩)
    · refine ⟨.inl ⟨i,by omega,rfl⟩,?_⟩
      rintro ⟨y,h,(⟨k,_,rfl⟩|⟨_,rfl⟩),hh,he⟩
      · exact line_free (plus_gaps r) (by omega : i ≤ a-1) hh he
      have := Nat.mul_le_mul_right d (by omega : i ≤ j)
      have ej : (j-1)*d+d=j*d := by rw [← Nat.succ_mul,show (j-1).succ=j by omega]
      omega
    refine ⟨.inr ⟨hj,rfl⟩,?_⟩
    rintro ⟨y,h,(⟨k,hk,rfl⟩|⟨_,rfl⟩),hh,he⟩
    · exact moving_diff r ht ea ez hj small hk hh.1 he
    have := hh.2
    omega
  exact ⟨late_stability (E := fun j x => j ≤ t ∧ x=z+(j-1)*d)
    (by omega) dp hd all (by intro j x h h'; omega) (by omega),all⟩
end TraceIndex
