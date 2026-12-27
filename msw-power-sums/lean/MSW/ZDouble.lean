module

public import MSW.ZDoubleRepeated
public import MSW.ZCyclo

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place

namespace ZDouble

lemma splitEven {n : ℤ} (hn : Even n) (np : n≠0) :
    ∃ (i : ℕ) (d : ℤ), Odd d ∧ n=2^(i+1)*d := by
  obtain ⟨i,d,ip,hd,eq⟩ := ZCyclo.even_data np (Int.not_odd_iff_even.mpr hn)
  cases i with
  | zero => omega
  | succ i => exact ⟨i,d,hd,eq⟩

end ZDouble

open ZDouble
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {m n N : ℤ}

/-- At two even zeros both residue pairs must be cyclotomic.
This statement requires neither a gcd condition nor a nontorsion assumption. -/
theorem ztwo_even_impossible (hm : Odd m) (hn : Even n) (hN : Even N)
    (np : n≠0) (nP : N≠0) (ne : n ≠ N) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (zn : ZS x y n=0) (zN : ZS x y N=0)
    (nc : 1+D.rd x^n*D.rd y^n≠0) : False := by
  obtain ⟨t,ht,_,ex,ey⟩ := D.zlow_even hm hn x y hx hy zm zn nc
  obtain ⟨i,d,hd,rfl⟩ := ZDouble.splitEven hn np
  obtain ⟨j,e,he,rfl⟩ := ZDouble.splitEven hN nP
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

end MSW.Place
