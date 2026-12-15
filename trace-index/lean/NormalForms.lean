import Fiber
namespace TraceIndex
variable {S : Semigroup} {q a b d p n h z i j k x y r t : Nat}

/-- A minimal exponent cannot have a non-minimal homogeneous factor. -/
theorem factor_min (hs : Minimal S j (x+y)) (hy : Power S k y)
    (hx : Power S i x) (len : i+k ≤ j) : Minimal S i x := by
  refine ⟨hx,?_⟩
  rintro ⟨u,v,hu,hv,he⟩
  exact hs.2 ⟨_,_,power_mono len (power_product hu hy),hv,by omega⟩

theorem z_square (hz : B S z) (hd : B S d)
    (bad : ∃ v w, Power S 2 v ∧ M S w ∧ 2*z=v+w)
    (deg : i+k≤j) (hm : Minimal S j (i*d+k*z)) : k≤1 := by
  by_cases hh : 2≤k
  · have hx := power_of_sum (repeatStep hz 2)
    have pow := power_product (line_power hd (Nat.le_refl i))
      (power_of_sum (repeatStep hz (k-2)))
    have eq : 2*z+(i*d+(k-2)*z)=i*d+k*z := by
      have ee : 2*z+(k-2)*z=k*z := by rw [← Nat.add_mul,Nat.add_sub_of_le hh]
      omega
    rw [← eq] at hm
    exact False.elim ((factor_min hm pow hx (by omega)).2 bad)
  omega

theorem fixed_normal (f : Fixed S q a d b n h z)
    (mix : M S (z+d)) (pair : ∃ y, M S y ∧ z+z=2*d+y)
    (hj : 1≤j) (deg : i+k≤j) :
    Minimal S j (i*d+k*z) ↔
      (k=0 ∧ (i ≤ fixedRho a n d ∨ (n=d+1 ∧ i=a-1))) ∨
      (k=1 ∧ i=0 ∧ (n ≤ d+1 ∨ j < (n-1)*q+3)) := by
  obtain ⟨u,hu,eu⟩ := pair
  have hd := (f.hz d).mpr (.inr (.inl rfl))
  have hz := (f.hz z).mpr (.inr (.inr rfl))
  have dp := f.minus.dPos
  have pa := f.minus.aPos
  have al := f.large
  have bal := f.balance
  have hn := f.hn
  have all := (fixed_all f mix.1 ⟨_,hu.1,eu⟩).2
  have tie : n=d+1 → z=(a-1)*d := by
    intro eq
    rw [show n-1=d by omega] at bal
    omega
  constructor
  · intro hm
    have kl := z_square hz hd ⟨_,_,line_power hd (Nat.le_refl 2),hu,by rw [Nat.two_mul]; exact eu⟩ deg hm
    by_cases k0 : k=0
    · rw [k0,Nat.zero_mul,Nat.add_zero] at hm
      refine .inl ⟨k0,?_⟩
      rcases (all j _ hj).mp hm with ⟨v,hv,ev⟩|⟨_,ez⟩
      · have := Nat.eq_of_mul_eq_mul_right dp ev
        exact .inl (by omega)
      have hi : i<a := by
        by_cases h : a≤i
        · have ma := Nat.mul_pos dp pa
          exact False.elim (hm.2 ⟨_,_,line_power hd (show i-a≤j by omega),
            ⟨multiples f.minus.aMem.1 d,ma⟩,by
              rw [Nat.mul_comm d a,← Nat.add_mul,Nat.sub_add_cancel h]⟩)
        omega
      by_cases h : i ≤ fixedRho a n d
      · exact .inl h
      have ia : i=a-1 := by unfold fixedRho at h; split at h <;> omega
      rw [ia] at ez
      have := Nat.eq_of_mul_eq_mul_right pa (by omega : d*a=(n-1)*a)
      exact .inr ⟨by omega,ia⟩
    have k1 : k=1 := by omega
    rw [k1,Nat.one_mul] at hm
    have iz : i=0 := by
      by_cases ne : i≠0
      · have ee : (i-1)*d+d=i*d := by rw [← Nat.succ_mul,show (i-1).succ=i by omega]
        exact False.elim (hm.2 ⟨_,_,line_power hd (show i-1≤j by omega),mix,by omega⟩)
      omega
    rw [iz,Nat.zero_mul,Nat.zero_add] at hm
    refine .inr ⟨k1,iz,?_⟩
    by_cases le : n ≤ d+1
    · exact .inl le
    by_cases lt : j<(n-1)*q+3
    · exact .inr lt
    obtain ⟨v,w,hv,hw,ee⟩ := f.drop (by omega) (show (n-1)*q+3≤j by omega)
    exact False.elim (hm.2 ⟨_,_,line_power hd hv,hw,ee⟩)
  rintro (⟨rfl,hi⟩ | ⟨rfl,rfl,hi⟩)
  · rw [Nat.zero_mul,Nat.add_zero,all _ _ hj]
    rcases hi with h|⟨h,he⟩
    · exact .inl ⟨i,by omega,rfl⟩
    exact .inr ⟨.inl (by omega),by rw [he,tie h]⟩
  rw [Nat.zero_mul,Nat.zero_add,Nat.one_mul,all _ _ hj]
  exact .inr ⟨hi,rfl⟩

theorem moving_normal (rd : Plus S q a d b p) (hq : 2≤q) (ht : t=(p-1)*q+2)
    (ea : a=2*t) (ez : z=(p-1)*a+t*d) (hz : Three S d z)
    (mix : M S (z+z)) (pair : ∃ y, M S y ∧ z=2*d+y)
    (hj : 1≤j) (deg : i+k≤j) :
    Minimal S j (i*d+k*z) ↔
      (k=0 ∧ i<a) ∨ (k=1 ∧ i+1=j ∧ j≤t) := by
  obtain ⟨u,hu,eu⟩ := pair
  have hd := (hz d).mpr (.inr (.inl rfl))
  have hstep := (hz z).mpr (.inr (.inr rfl))
  have dp := rd.dPos
  have pa := rd.aPos
  have dz : d<z := by omega
  have ej : (j-1)*d+d=j*d := by rw [← Nat.succ_mul,show (j-1).succ=j by omega]
  have all := (moving_all rd hq ht ea ez hz dz mix.1 ⟨_,hu.1,eu⟩).2
  constructor
  · intro hm
    have kl := z_square hstep hd ⟨_,_,power_zero S 2,mix,by rw [Nat.two_mul, Nat.zero_add]⟩ deg hm
    by_cases k0 : k=0
    · rw [k0,Nat.zero_mul,Nat.add_zero] at hm
      rcases (all _ _ hj).mp hm with ⟨v,hv,ev⟩|⟨_,eq⟩
      · have := Nat.eq_of_mul_eq_mul_right dp ev
        exact .inl ⟨k0,by omega⟩
      have := Nat.mul_le_mul_right d (show i≤j by omega)
      omega
    have k1 : k=1 := by omega
    rw [k1,Nat.one_mul] at hm
    have top : i+1=j := by
      by_cases h : i+2 ≤ j
      · exact False.elim (hm.2 ⟨_,_,line_power hd h,hu,by rw [Nat.add_mul i 2]; omega⟩)
      omega
    rw [show i=j-1 by omega,Nat.add_comm] at hm
    rcases (all _ _ hj).mp hm with ⟨v,hv,ev⟩|⟨le,_⟩
    · have := Nat.mul_le_mul_right d (show v≤j by omega); omega
    exact .inr ⟨k1,top,le⟩
  rintro (⟨rfl,hi⟩ | ⟨rfl,top,le⟩)
  · rw [Nat.zero_mul,Nat.add_zero,all _ _ hj]
    exact .inl ⟨i,by omega,rfl⟩
  rw [Nat.one_mul,all _ _ hj]
  exact .inr ⟨le,by rw [show i=j-1 by omega,Nat.add_comm]⟩
end TraceIndex
