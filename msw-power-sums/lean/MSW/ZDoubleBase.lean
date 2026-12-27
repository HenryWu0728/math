module

public import MSW.ZTwoOdd

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {m n N : ℤ} {t : ℕ}

/-- With two even degrees either both coordinates are torsion, or all
three residue pairs are cyclotomic. -/
theorem ztwo_even_base (hm : Odd m) (hn : Even n) (hN : Even N)
    (np : n≠0) (nP : N≠0) (ne : n ≠ N) (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (zn : ZS x y n=0) (zN : ZS x y N=0)
    (ht : 0<t) (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t) :
    (∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1) ∨
      ((D.rd x^m)^3=1 ∧ (D.rd y^m)^3=1 ∧ (D.rd x^n)^3=1 ∧
       (D.rd y^n)^3=1 ∧ (D.rd x^N)^3=1 ∧ (D.rd y^N)^3=1) := by
  have cc : 1+D.rd x^n*D.rd y^n=0 := by
    by_contra h
    exact D.ztwo_even_impossible hm hn hN np nP ne x y hx hy zm zn zN h
  have cd : 1+D.rd x^N*D.rd y^N=0 := by
    by_contra h
    exact D.ztwo_even_impossible hm hN hn nP np ne.symm x y hx hy zm zN zn h
  obtain ⟨a,b,_⟩ := D.odd_cube (D.zsum zn) cc
  obtain ⟨c,d,_⟩ := D.odd_cube (D.zsum zN) cd
  by_cases h : 1+D.rd x^m*D.rd y^m=0
  · obtain ⟨e,f,_⟩ := D.odd_cube (D.zsum zm) h
    exact .inr ⟨e,f,a,b,c,d⟩
  left
  obtain ⟨i,r,hr,rfl⟩ := ZDouble.splitEven hn np
  obtain ⟨j,s,hs,rfl⟩ := ZDouble.splitEven hN nP
  have li : D.e<t*2^(i+1) := lt_of_not_ge fun le =>
    h (ZWindow.low_cyclo D hm hr hx hy zm zn cc ht et ey le)
  have lj : D.e<t*2^(j+1) := lt_of_not_ge fun le =>
    h (ZWindow.low_cyclo D hm hs hx hy zm zN cd ht et ey le)
  rcases le_total i j with le|le
  · obtain ⟨v,hv⟩ := pow_dvd_pow (2:ℤ) (Nat.succ_le_succ le)
    rw [hv,mul_assoc] at zN c d ne nP
    exact ZDouble.highBoth D hx hy et ey li (ZCyclo.odd_ne hr) (right_ne_zero_of_mul nP)
      (fun e => ne (congrArg (_ * ·) e)) zn zN a b c d
  · obtain ⟨v,hv⟩ := pow_dvd_pow (2:ℤ) (Nat.succ_le_succ le)
    rw [hv,mul_assoc] at zn a b ne np
    exact ZDouble.highBoth D hx hy et ey lj (right_ne_zero_of_mul np) (ZCyclo.odd_ne hs)
      (fun e => ne (congrArg (_ * ·) e)) zn zN a b c d

variable {e : ℤ} {x y : R}

theorem zodd_base (hm : Odd m) (he : Odd e) (me : m<e) (hn : Even n) (np : n≠0)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (ze : ZS x y e=0) (zn : ZS x y n=0)
    (ht : 0<t) (te : t<D.e) (et : D.Ex (x-D.lf (D.rd x)) t)
    (ey : D.Ex (y-D.lf (D.rd y)) t) :
    (D.rd x^m)^3=1 ∧ (D.rd y^m)^3=1 ∧ (D.rd x^e)^3=1 ∧
    (D.rd y^e)^3=1 ∧ (D.rd x^n)^3=1 ∧ (D.rd y^n)^3=1 := by
  have xe : D.rd x^m=D.rd x^e := by
    by_contra ne
    exact te.not_ge (et.le (Double.modTwo D (D.zodd_unram hm he zm ze ne).1.two))
  have ye : D.rd y^m=D.rd y^e := by
    have q := D.zsum ze
    rw [←xe] at q
    exact add_left_cancel ((D.zsum zm).trans q.symm)
  obtain ⟨i,d,hd,rfl⟩ := ZDouble.splitEven hn np
  have cc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)=0 := by
    by_contra nc
    exact ZWindow.noncyclo D hm he me hd hx hy zm ze zn nc ht et ey
  have cy : 1+D.rd x^m*D.rd y^m=0 := by
    rcases le_or_gt (t*2^(i+1)) D.e with le|gt
    · exact ZWindow.low_cyclo D hm hd hx hy zm zn cc ht et ey le
    have exists_j : ∃ j : ℕ, D.e ≤ t*2^j := ⟨i+1,gt.le⟩
    let j := Nat.find exists_j
    have lt : j ≤ i+1 := Nat.find_min' exists_j gt.le
    have hi : D.e ≤ t*2^j := Nat.find_spec exists_j
    have jp : 0<j := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,pow_zero,mul_one] at hi
      omega
    have lo : t*2^(j-1)<D.e := lt_of_not_ge (Nat.find_min exists_j (show j-1<j by omega))
    have eq : 2^(i+1)*d = 2^(j-1+1)*(2^(i+1-j)*d) := by
      rw [Nat.sub_add_cancel jp,←mul_assoc,←pow_add,Nat.add_sub_of_le lt]
    rw [eq] at zn cc
    exact ZWindow.high D hm he me hx hy zm ze zn (mul_ne_zero (by norm_num) (ZCyclo.odd_ne hd)) cc ht et ey lo
      (by rwa [Nat.sub_add_cancel jp])
  obtain ⟨a,b,_⟩ := D.odd_cube (D.zsum zm) cy
  obtain ⟨r,s,_⟩ := D.odd_cube (D.zsum zn) cc
  exact ⟨a,b,xe ▸ a,ye ▸ b,r,s⟩

end MSW.Place
