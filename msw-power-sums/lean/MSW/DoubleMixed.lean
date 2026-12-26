module

public import MSW.DoubleRows

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T Z W : R} {m d i t h j n g : ℕ}

omit [CharP k 2] [PerfectRing k 2] in
lemma growZ (et : D.Ex T t) (e : T^(2^(i+1)*h)=2*Z) (ht : 0<t) (hh : 1<h)
    (he : t*(2^(i+1)*h)=D.e) (hz : D.Ex (delta D Z) (t*2^i))
    (lo : t*2^g < D.e) (hi : D.e ≤ t*2^(g+1)) :
    ∃ Z' s, T^(2^(g+1))=2*Z' ∧ D.Ex (delta D Z') s ∧ 0<s ∧ s<t*2^g := by
  obtain ⟨Z',hz'⟩ := D.at_two.dvd ((et.pow _).lo.down hi)
  rcases hi.eq_or_lt with eq|lt
  · have hq := Nat.eq_of_mul_eq_mul_left ht (he.trans eq)
    have hlt : 2^i<2^g := by
      have hb := Nat.mul_lt_mul_of_pos_left hh (show 0<2^(i+1) by positivity)
      rw [hq,mul_one,pow_succ,pow_succ] at hb
      omega
    exact ⟨Z,_,hq ▸ e,hz,by positivity,Nat.mul_lt_mul_of_pos_left hlt ht⟩
  · have ex := (et.pow _).div D.at_two hz'
    have l : 0 < t*2^(g+1)-D.e := by omega
    have hlt : t*2^(g+1)-D.e < t*2^g := by
      have htp : 0<t*2^g := by positivity
      rw [pow_succ,← mul_assoc];omega
    exact ⟨Z',_,hz',by simpa [delta,ex.lo.red l] using ex,l,hlt⟩

omit [PerfectRing k 2] in
lemma baseNoncyclic (H : Contact D x y m d i t h Z) (hh : 1<h)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0) :
    1+D.rd x^m*D.rd y^m≠0 := by
  obtain ⟨a,b⟩ := H.agree hh
  intro e
  apply nc
  rw [Nat.mul_comm,pow_mul,pow_mul,a,b,←mul_pow,
    show D.rd x^m*D.rd y^m=1 by grind,one_pow,CharTwo.add_self_eq_zero]

variable [CharZero R]

lemma mixedHigh (hm : Odd m) (hd : Odd d) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (zd : S x y (2^(i+1)*d)=0)
    (zn : S x y (2^(g+1)*n)=0) (np : 0<n) (ht : 0<t)
    (ex : D.Ex (x-D.lf (D.rd x)) t)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0)
    (cc : 1+D.rd x^(2^(g+1)*n)*D.rd y^(2^(g+1)*n)=0)
    (H : Contact D x y m d i t h Z) (lo : t*2^g<D.e) (hi : D.e ≤ t*2^(g+1)) : False := by
  have he := H.depth
  have hp := H.pos
  have et := D.odd_ex hm hx ex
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
    have row := line D (D.odd_sum zd) hd (lv.eval D zd)
    obtain ⟨l,r,_,u⟩ := lv.equalRows D hx hy (D.odd_sum zm) (et.pow _) hh H.low (D.odd_sum zd) row
    have e := lv.cyline D zn cc np l r lo (by omega)
    obtain ⟨u',v'⟩ := u _ _ (D.odd_sum zn) e
    exact nc (by rw [u',v'];exact cc)
  · have hgt : 1<h := by omega
    obtain ⟨Z',s,hz',hs,sp,sl⟩ := growZ D et H.eq ht hgt he (H.exact hgt) lo hi
    obtain ⟨L,M,lv⟩ := level D hm hx hy zm hz'
    exact baseNoncyclic D H hgt nc (lv.highRow D hx hy (D.odd_sum zm) et sl lo hs sp zn np cc)

lemma mixed (hm : Odd m) (hd : Odd d) (hn : Odd n) (jp : 0<j)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : S x y m=0)
    (zd : S x y (2^(i+1)*d)=0) (zn : S x y (2^j*n)=0) (ht : 0<t)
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
  obtain ⟨v,hv⟩ := pow_dvd_pow 2 gj
  rw [hv,mul_assoc] at zn cc
  have vp : 0<v := Nat.pos_of_mul_pos_left (hv ▸ (show 0<2^j by positivity))
  exact mixedHigh D hm hd hx hy zm zd zn (Nat.mul_pos vp hn.pos) ht ex nc cc H lo hi

end MSW.Place.Double
