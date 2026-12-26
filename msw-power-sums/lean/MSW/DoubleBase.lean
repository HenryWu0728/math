module

public import MSW.DoubleDeep
public import MSW.TwoOdd

@[expose] public section
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {m n N t : ℕ}

/-- With two even degrees either both coordinates are torsion, or all
three residue pairs are cyclotomic. -/
theorem two_even_base (hm : Odd m) (hn : Even n) (hN : Even N)
    (np : 0<n) (nP : 0<N) (ne : n ≠ N) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (zn : S x y n=0) (zN : S x y N=0)
    (ht : 0<t) (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t) :
    (∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1) ∨
      ((D.rd x^m)^3=1 ∧ (D.rd y^m)^3=1 ∧ (D.rd x^n)^3=1 ∧
       (D.rd y^n)^3=1 ∧ (D.rd x^N)^3=1 ∧ (D.rd y^N)^3=1) := by
  have cc : 1+D.rd x^n*D.rd y^n=0 := by
    by_contra h
    exact D.two_even_impossible hm hn hN np nP ne x y hx hy zm zn zN h
  have cd : 1+D.rd x^N*D.rd y^N=0 := by
    by_contra h
    exact D.two_even_impossible hm hN hn nP np ne.symm x y hx hy zm zN zn h
  obtain ⟨a,b,_⟩ := D.odd_cube (D.odd_sum zn) cc
  obtain ⟨c,d,_⟩ := D.odd_cube (D.odd_sum zN) cd
  by_cases h : 1+D.rd x^m*D.rd y^m=0
  · obtain ⟨e,f,_⟩ := D.odd_cube (D.odd_sum zm) h
    exact .inr ⟨e,f,a,b,c,d⟩
  left
  obtain ⟨i,r,hr,rfl⟩ := Double.splitEven hn np
  obtain ⟨j,s,hs,rfl⟩ := Double.splitEven hN nP
  have li : D.e<t*2^(i+1) := lt_of_not_ge fun le =>
    h (Window.low_cyclo D hm hr hx hy zm zn cc ht et ey le)
  have lj : D.e<t*2^(j+1) := lt_of_not_ge fun le =>
    h (Window.low_cyclo D hm hs hx hy zm zN cd ht et ey le)
  rcases le_total i j with le|le
  · obtain ⟨v,hv⟩ := pow_dvd_pow 2 (Nat.succ_le_succ le)
    rw [hv,mul_assoc] at zN c d ne nP
    exact Double.highBoth D hx hy et ey li hr.pos (Nat.pos_of_mul_pos_left nP)
      (fun e => ne (congrArg (_ * ·) e)) zn zN a b c d
  · obtain ⟨v,hv⟩ := pow_dvd_pow 2 (Nat.succ_le_succ le)
    rw [hv,mul_assoc] at zn a b ne np
    exact Double.highBoth D hx hy et ey lj (Nat.pos_of_mul_pos_left np) hs.pos
      (fun e => ne (congrArg (_ * ·) e)) zn zN a b c d

end MSW.Place
