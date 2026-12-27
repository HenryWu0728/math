module

public import MSW.ZDoubleRows

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZDouble
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T Z W : R} {m d n : ℤ} {i t h j g : ℕ}

open Double (growZ)

omit [PerfectRing k 2] in
lemma baseNoncyclic (H : Contact D x y m d i t h Z) (hh : 1<h)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0) :
    1+D.rd x^m*D.rd y^m≠0 := by
  obtain ⟨a,b⟩ := H.agree hh
  intro e
  apply nc
  rw [fqpow,fqpow,a,b,←mul_pow,
    show D.rd x^m*D.rd y^m=1 by grind,one_pow,CharTwo.add_self_eq_zero]

variable [CharZero R]

lemma mixedHigh (hm : Odd m) (hd : Odd d) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (zd : ZS x y (2^(i+1)*d)=0)
    (zn : ZS x y (2^(g+1)*n)=0) (np : n≠0) (ht : 0<t)
    (ex : D.Ex (x-D.lf (D.rd x)) t)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0)
    (cc : 1+D.rd x^(2^(g+1)*n)*D.rd y^(2^(g+1)*n)=0)
    (H : Contact D x y m d i t h Z) (lo : t*2^g<D.e) (hi : D.e ≤ t*2^(g+1)) : False := by
  have he := H.depth
  have hp := H.pos
  have et := D.zodd_ex hm hx ex
  by_cases h1 : h=1
  · subst h
    rw [mul_one] at he
    have gi : g = i := by
      rcases lt_trichotomy g i with lt|eq|lt
      · have : t*2^(g+1) < t*2^(i+1) := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1<2)
          (Nat.succ_lt_succ lt)) ht
        omega
      · exact eq
      · have := Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0<2)
          (show i+1 ≤ g by omega))
        omega
    subst g
    have hz := H.eq
    rw [mul_one] at hz
    obtain ⟨L,M,lv⟩ := level D hm hx hy zm hz
    have hh : t*2^i+t*2^i=D.e := by rw [pow_succ,← mul_assoc] at he;omega
    have row := line D (D.zsum zd) hd (lv.eval D zd)
    obtain ⟨l,r,_,u⟩ := lv.equalRows D hx hy (D.zsum zm) (et.pow _) hh H.low (D.zsum zd) row
    have e := lv.cyline D zn cc np l r lo (by omega)
    obtain ⟨u',v'⟩ := u _ _ (D.zsum zn) e
    exact nc (by rw [u',v'];exact cc)
  · have hgt : 1<h := by omega
    obtain ⟨Z',s,hz',hs,sp,sl⟩ := growZ D et H.eq ht hgt he (H.exact hgt) lo hi
    obtain ⟨L,M,lv⟩ := level D hm hx hy zm hz'
    exact baseNoncyclic D H hgt nc (lv.highRow D hx hy (D.zsum zm) et sl lo hs sp zn np cc)

lemma mixed (hm : Odd m) (hd : Odd d) (hn : Odd n) (jp : 0<j)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : ZS x y m=0)
    (zd : ZS x y (2^(i+1)*d)=0) (zn : ZS x y (2^j*n)=0) (ht : 0<t)
    (ex : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0)
    (cc : 1+D.rd x^(2^j*n)*D.rd y^(2^j*n)=0)
    (H : Contact D x y m d i t h Z) : False := by
  rcases lt_or_ge (t*2^j) D.e with lt|ge
  · exact mixedLow D hm hn jp hx hy zm zn ht ex ey nc cc H lt
  let a := 2^(i+1)*h
  have ha : 2 ≤ a := (Below.succPow (Nat.succ_pos i)).trans (Nat.le_mul_of_pos_right _ H.pos)
  let g := Nat.log 2 (a-1)
  have l : 2^g<a := by
    have : 2^g ≤ a-1 := Nat.pow_log_le_self 2 (by omega)
    omega
  have r : a ≤ 2^(g+1) := by
    have hh : a-1 < 2^(g+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) (a-1)
    omega
  have he : t*a=D.e := H.depth
  have lo : t*2^g<D.e := by rw [← he];exact Nat.mul_lt_mul_of_pos_left l ht
  have hi : D.e≤t*2^(g+1) := by rw [←he];exact Nat.mul_le_mul_left _ r
  have gj : g+1 ≤ j := by
    by_contra! hh
    exact lo.not_ge (ge.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  obtain ⟨v,hv⟩ := pow_dvd_pow (2:ℤ) gj
  have vp : v ≠ 0 := by intro e; rw [e,mul_zero] at hv; exact (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0)) hv
  rw [hv,mul_assoc] at zn cc
  exact mixedHigh D hm hd hx hy zm zd zn (mul_ne_zero vp (ZCyclo.odd_ne hn)) ht ex nc cc H lo hi

end MSW.Place.ZDouble
