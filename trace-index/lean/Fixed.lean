import Moving
namespace TraceIndex
variable {S : Semigroup} {q a b d n i j k x y z h t : Nat}

structure Fixed (S : Semigroup) (q a d b n h z : Nat) : Prop where
  minus : Minus S q a d b n
  hq : 2 ≤ q
  hn : 2 ≤ n
  hh : 2 ≤ h
  ea : a=(h-1)*q+4
  he : h+d+1=2*n
  ez : b=a+z
  hz : Three S d z

theorem Fixed.large (r : Fixed S q a d b n h z) : q+4 ≤ a := by
  have := Nat.mul_le_mul_right q (show 1 ≤ h-1 by have := r.hh; omega)
  rw [Nat.one_mul] at this
  have := r.ea
  omega

theorem Fixed.balance (r : Fixed S q a d b n h z) :
    z+d*a=(a-1)*d+(n-1)*a := by
  have eq := r.minus.eq
  have ez := r.ez
  have en : (n-1)*a+a=n*a := by
    rw [← Nat.succ_mul,show (n-1).succ=n by have := r.hn; omega]
  have ed : (a-1)*d+d=a*d := by
    rw [← Nat.succ_mul,show (a-1).succ=a by have := r.large; omega]
  rw [Nat.mul_comm d a]; omega

theorem Fixed.gaps (r : Fixed S q a d b n h z) : GapTo S d (a-2) := by
  intro i hi hl
  rw [minus_small r.minus hi (by omega)]
  have hlt : d/n < 2 := (Nat.div_lt_iff_lt_mul r.minus.pos).mpr
    (by have := r.he; omega)
  omega

theorem Fixed.no_lower (r : Fixed S q a d b n h z)
    (hi : i ≤ a-2) (hx : S.H x) (ex : i*d=z+x) : False := by
  have eb := r.minus.eq
  have ez := r.ez
  have eq : (i+1)*d=x+(n-1)*a := by
    have en : (n-1)*a+a=n*a := by
      rw [← Nat.succ_mul,show (n-1).succ=n by have := r.hn; omega]
    rw [Nat.succ_mul]; omega
  by_cases hlt : i+1 ≤ a-2
  · exact r.gaps _ (by omega) hlt (by rw [eq]; exact S.add hx (multiples r.minus.aMem.1 _))
  have bal := r.balance
  have al := r.large
  rw [show i+1=a-1 by omega] at eq
  have rel : (n-1)*a+(n-1)*a+a=h*a+d*a := by
    rw [← Nat.add_mul,← Nat.succ_mul,← Nat.add_mul h,
      show (n-1+(n-1)).succ=h+d by have := r.he; have := r.hn; omega]
  have hb := ((r.minus.layout b).mpr (.inr rfl))
  have pa := r.minus.aPos
  have hm := Nat.mul_pos (show 0<h-1 by have := r.hh; omega) pa
  have ee : (h-1)*a+a=h*a := by
    rw [← Nat.succ_mul,show (h-1).succ=h by have := r.hh; omega]
  exact hb.2 _ _ r.minus.aMem ⟨S.add hx (multiples r.minus.aMem.1 (h-1)),by omega⟩ (by omega)

theorem Fixed.threshold (r : Fixed S q a d b n h z)
    (gt : d+1<n) : a-1=(n-1)*q+3+(n-1-d)*q := by
  have hh := r.hh
  have hn := r.hn
  have he := r.he
  have ea := r.ea
  rw [Nat.add_right_comm,← Nat.add_mul,show n-1+(n-1-d)=h-1 by omega]
  omega

theorem Fixed.keeps (r : Fixed S q a d b n h z)
    (small : n ≤ d+1 ∨ j < (n-1)*q+3) (hi : i ≤ j)
    (hx : M S x) (ex : z=i*d+x) : False := by
  have ez := r.ez
  have hb := ((r.minus.layout b).mpr (.inr rfl))
  have dp := r.minus.dPos
  have al := r.large
  have bal := r.balance
  have px := hx.2
  by_cases hz : i=0
  · rw [hz,Nat.zero_mul] at ex
    exact hb.2 _ _ r.minus.aMem hx (by omega)
  by_cases le : n ≤ d+1
  · have hm := Nat.mul_le_mul_right a (show n-1 ≤ d by omega)
    have il : i < a-1 := by
      by_cases hn : a-1 ≤ i
      · have := Nat.mul_le_mul_right d hn; omega
      omega
    apply r.gaps (a-1-i) (by omega) (by omega)
    have hs := S.add hx.1 (multiples r.minus.aMem.1 (d-(n-1)))
    rw [sub_times] at hs
    rw [sub_times,show (a-1)*d-i*d=x+(d*a-(n-1)*a) by omega]
    exact hs
  have ht := r.threshold (by omega)
  have hm := Nat.mul_le_mul_right a (show d ≤ n-1 by omega)
  have im := Nat.mul_le_mul_right d (show i ≤ a-1 by omega)
  have ee : x=(n-1-d)*a+(a-1-i)*d := by rw [sub_times (n-1) d,sub_times (a-1) i]; omega
  have hmul := Nat.mul_le_mul_right n (show 1 ≤ a-(a-1-i) by omega)
  rw [Nat.one_mul] at hmul
  have hn := r.hn
  have hmem := hx.1
  rw [ee,minus_membership r.minus (by omega)] at hmem
  omega

def fixedRho (a n d : Nat) := if n ≤ d+1 then a-2 else a-1

theorem Fixed.early (r : Fixed S q a d b n h z) (hi : i ≤ fixedRho a n d)
    (hx : M S x) (he : i*d=z+x) : False := by
  by_cases h1 : i ≤ a-2
  · exact r.no_lower h1 hx.1 he
  unfold fixedRho at hi
  split at hi
  · omega
  next ng =>
    have ht := r.balance
    have cmp := Nat.mul_le_mul_right a (show d ≤ n-1 by omega)
    have := Nat.mul_le_mul_right d hi
    have := hx.2
    omega

theorem Fixed.drop (r : Fixed S q a d b n h z)
    (gt : d+1<n) (hj : (n-1)*q+3 ≤ j) :
    ∃ i x, i ≤ j ∧ M S x ∧ z=i*d+x := by
  have hp := Nat.mul_pos (show 0<n-1-d by omega) r.minus.aPos
  have ht := r.threshold gt
  have bal := r.balance
  rw [ht,Nat.add_mul] at bal
  have cmp := Nat.mul_le_mul_right a (show d ≤ n-1 by omega)
  exact ⟨_,_,hj,⟨pure_C r.minus.layout (Nat.le_refl ((n-1-d)*q)),by omega⟩,
    by rw [sub_times (n-1) d]; omega⟩

theorem Fixed.full_gap (r : Fixed S q a d b n h z) : GapTo S d (fixedRho a n d) := by
  unfold fixedRho
  split
  · exact r.gaps
  next h =>
    intro k hk ha
    have hl : d/n < 1 := (Nat.div_lt_iff_lt_mul r.minus.pos).mpr (by rw [Nat.one_mul]; omega)
    rw [minus_small r.minus hk (by omega)]
    omega

theorem fixed_all (r : Fixed S q a d b n h z)
    (mix : S.H (z+d)) (pair : ∃ y, S.H y ∧ z+z=2*d+y) :
    FirstStable S (fixedRho a n d) ∧ ∀ j x, 1 ≤ j →
      (Minimal S j x ↔ Line d (min j (fixedRho a n d)) x ∨
         ((n ≤ d+1 ∨ j < (n-1)*q+3) ∧ x=z)) := by
  have hd := (r.hz d).mpr (.inr (.inl rfl))
  have hz := (r.hz z).mpr (.inr (.inr rfl))
  have dp := r.minus.dPos
  have al := r.large
  have eq := r.balance
  have stop : S.H ((a-1+1)*d) := by
    rw [Nat.sub_add_cancel r.minus.aPos,Nat.mul_comm]
    exact multiples r.minus.aMem.1 d
  have all : ∀ j x, 1 ≤ j →
      (Minimal S j x ↔ Line d (min j (fixedRho a n d)) x ∨
         ((n ≤ d+1 ∨ j < (n-1)*q+3) ∧ x=z)) := by
    intro j x hj
    let P := fun y => Line d j y ∨ (0 < j ∧ y=z)
    have exp : Expand S j P := fun _ hh => fixed_reduce r.hz mix pair hh
    have mem : ∀ y, P y → Power S j y := by
      rintro y (⟨i,hi,rfl⟩ | ⟨_,rfl⟩)
      · exact line_power hd hi
      exact power_of_sum (pad (.cons hz .nil) hj)
    rw [min_test exp mem]
    constructor
    · rintro ⟨hu,hn⟩
      rcases hu with ⟨i,hi,rfl⟩|⟨_,rfl⟩
      · by_cases h : i ≤ fixedRho a n d
        · exact .inl ⟨i,by omega,rfl⟩
        by_cases h' : a-1<i
        · obtain ⟨y,h',hy,hh,he⟩ := line_cut dp stop h' hi
          exact False.elim (hn ⟨_,_,.inl hy,hh,he⟩)
        unfold fixedRho at h
        split at h
        · have ii : i=a-1 := by omega
          have hm := Nat.mul_le_mul_right a (show n-1 ≤ d by omega)
          by_cases ht : n-1=d
          · rw [ht] at eq
            exact .inr ⟨.inl (by omega),by rw [ii]; omega⟩
          have hp := Nat.mul_pos (show 0<d-(n-1) by omega) r.minus.aPos
          exact False.elim (hn ⟨_,_,.inr ⟨hj,rfl⟩,
            ⟨multiples r.minus.aMem.1 (d-(n-1)),hp⟩,by rw [ii,sub_times d]; omega⟩)
        omega
      by_cases keep : n ≤ d+1 ∨ j < (n-1)*q+3
      · exact .inr ⟨keep,rfl⟩
      obtain ⟨i,h,hi,hh,he⟩ := r.drop (by omega) (by omega : (n-1)*q+3 ≤ j)
      exact False.elim (hn ⟨_,_,.inl ⟨i,hi,rfl⟩,hh,he⟩)
    rintro (⟨i,hi,rfl⟩|⟨small,rfl⟩)
    · refine ⟨.inl ⟨i,by omega,rfl⟩,?_⟩
      rintro ⟨y,h,(⟨k,_,rfl⟩|⟨_,rfl⟩),hh,he⟩
      · exact line_free r.full_gap (by omega : i ≤ fixedRho a n d) hh he
      exact r.early (by omega) hh he
    refine ⟨.inr ⟨hj,rfl⟩,?_⟩
    rintro ⟨y,h,(⟨k,hk,rfl⟩|⟨_,rfl⟩),hh,he⟩
    · exact r.keeps small hk hh he
    have := hh.2
    omega
  have hr : 2 ≤ fixedRho a n d := by unfold fixedRho; split <;> omega
  refine ⟨late_stability (E := fun j x => (n ≤ d+1 ∨ j < (n-1)*q+3) ∧ x=z)
    hr dp hd all (by intro j x h h'; omega) ?_,all⟩
  rintro ⟨_,he⟩
  unfold fixedRho at he
  split at he
  · exact r.no_lower (by omega : a-2≤a-2) S.zero he
  next ng =>
    have lt := Nat.mul_lt_mul_of_pos_right (show d<n-1 by omega) r.minus.aPos
    omega

end TraceIndex
