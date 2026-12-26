module

public import MSW.DoubleRepeated

@[expose] public section
noncomputable section
namespace MSW.Place

namespace Double

lemma splitEven {n : ℕ} (hn : Even n) (np : 0<n) :
    ∃ i d : ℕ, Odd d ∧ n=2^(i+1)*d := by
  obtain ⟨i,d,hd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd np.ne' 2 (by decide)
  cases i with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact (hd (he ▸ even_iff_two_dvd.mp hn)).elim
  | succ i => exact ⟨i,d,Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hd),he⟩

end Double

open Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {m n N : ℕ}

/-- At two even zeros both residue pairs must be cyclotomic.
This statement requires neither a gcd condition nor a nontorsion assumption. -/
theorem two_even_impossible (hm : Odd m) (hn : Even n) (hN : Even N)
    (np : 0<n) (nP : 0<N) (ne : n ≠ N) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (zn : S x y n=0) (zN : S x y N=0)
    (nc : 1+D.rd x^n*D.rd y^n≠0) : False := by
  obtain ⟨t,ht,_,ex,ey⟩ := D.low_even hm hn x y hx hy zm zn nc
  obtain ⟨i,d,hd,rfl⟩ := Double.splitEven hn np
  obtain ⟨j,e,he,rfl⟩ := Double.splitEven hN nP
  obtain ⟨h,Z,H⟩ := contact D hm hd x y hx hy zm zn nc ht ex ey
  by_cases cy : 1+D.rd x^(2^(j+1)*e)*D.rd y^(2^(j+1)*e)=0
  · exact mixed D hm hd he (Nat.succ_pos _) hx hy zm zn zN ht ex ey nc cy H
  obtain ⟨g,W,G⟩ := contact D hm he x y hx hy zm zN cy ht ex ey
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact unequal D ht H G lt
  · rcases lt_trichotomy d e with lt|rfl|lt
    · have hh := shared D hm hd he lt hx hy zn zN ht ex ey H
      subst h
      exact repeated D hm hd he lt hx hy zm zn zN ht ex nc H
    · exact ne rfl
    · have hg := shared D hm he hd lt hx hy zN zn ht ex ey G
      subst g
      exact repeated D hm he hd lt hx hy zm zN zn ht ex cy G
  · exact unequal D ht G H lt

theorem two_even (hm : Odd m) (hn : Even n) (hN : Even N)
    (np : 0<n) (nP : 0<N) (ne : n ≠ N) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (zn : S x y n=0) (zN : S x y N=0)
    (nc : 1+D.rd x^n*D.rd y^n≠0) : ∃ t : ℕ, 0<t ∧ x^t=1 ∧ y^t=1 :=
  (D.two_even_impossible hm hn hN np nP ne x y hx hy zm zn zN nc).elim

end MSW.Place
