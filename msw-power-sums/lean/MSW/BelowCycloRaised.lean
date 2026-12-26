module

public import MSW.BelowCycloTwoOdd

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k}
variable {x y : R} {j t m d i h n r l N : ℕ}
variable {b : Base D x y m} {w : Window b}

theorem odd_power_eq {i j a b : ℕ} (oa : Odd a) (ob : Odd b)
    (e : 2^i*a=2^j*b) : i=j := by
  have le {i j a b : ℕ} (oa : Odd a) (e : 2^i*a=2^j*b) : j ≤ i := by
    by_contra! h
    have dv : 2^(i+1) ∣ 2^i*a := e ▸ ((pow_dvd_pow 2 h).trans (dvd_mul_right _ _))
    rw [pow_succ,Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))] at dv
    exact Nat.not_even_iff_odd.mpr oa (even_iff_two_dvd.mpr dv)
  exact Nat.le_antisymm (le ob e.symm) (le oa e)

theorem Window.factor (ij : w.i<j) (od : Odd d) :
    ∃ r : ℕ, 0<r ∧ 2^j*d=2^w.i*2*r := by
  obtain ⟨r,er⟩ := (pow_dvd_pow (2:ℕ) (show w.i+1≤j by omega)).trans (dvd_mul_right (2^j) d)
  rw [pow_succ] at er
  have np : 0<2^j*d := Nat.mul_pos (Nat.pow_pos (by decide))
    (by rw [Nat.odd_iff] at od;omega)
  exact ⟨r,Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at er;omega),er⟩

theorem Base.transform (b : Base D x y m) (j : ℕ)
    (ex : D.lf (D.rd x)^d=b.A) :
    D.lf (D.rd (x^(2^j))^d)=b.A^(2^j) := by
  rw [map_pow D.rd,pow_right_comm (D.rd x),map_pow D.lf,map_pow D.lf,ex]

theorem Window.level (w : Window b) (le : j ≤ w.i) : b.t*2^j < D.e := by
  have h := Nat.mul_le_mul_left b.t (Nat.pow_le_pow_right (by decide : 0<2) le)
  exact h.trans_lt (w.hd.le.trans_lt w.de)

theorem Window.cube (w : Window b) (e : D.Lo (b.T^(2^w.i)+w.s^2) D.e)
    (de : 3*w.d=2*D.e) : D.Lo ((b.T^(2^w.i))^3-2^2) (3*w.d+1) := by
  have dp := w.dp
  have lt := w.de
  let M := b.T^(2^w.i)
  have es : M^2=2*w.s := w.es
  apply w.tq.cancel
  have l : D.Lo (M^4+2^2*M) (3*D.e) :=
    (((D.at_two.lo.pow 2).mul e).down (by omega : 3*D.e ≤ _)).as_eq
      (by change 2^2*(M+w.s^2)=_;linear_combination -(M^2+2*w.s)*es)
  have f := ((D.at_two.lo.pow 3).mul w.tq.lo).neg
  exact l.combine f (by unfold M;ring) (by omega) (by omega)

variable [CharP k 2]

theorem Base.raised (b : Base D x y m) (od : Odd d) (le : b.t*2^j ≤ D.e)
    (ex : D.lf (D.rd x)^d=b.A) :
    D.Lo ((x^(2^j))^d - D.lf (D.rd (x^(2^j))^d) - b.T^(2^j)) (b.t*2^j+1) ∧
    D.Ex ((x^(2^j))^d - D.lf (D.rd (x^(2^j))^d)) (b.t*2^j) := by
  have xp : x^d = b.A*b.u^d := by conv => lhs;rw [b.ex,mul_pow,ex]
  let r := x^d-b.A
  have hr := ((b.leading od).1.left b.A).as_eq (b:=r-b.T)
    (by unfold r;rw [xp];linear_combination -b.T*b.pair.prod)
  have h : D.Lo ((x^(2^j))^d - D.lf (D.rd (x^(2^j))^d) - b.T^(2^j)) (b.t*2^j+1) := by
    rw [b.transform j ex,pow_right_comm x _ d]
    have hr' : D.Lo (r-1*b.T) (min (D.e+b.t) (2*b.t)) := by rw [one_mul];exact hr
    have p := leading_pow b.et b.tp hr' le
    rw [one_pow,one_mul] at p
    have l : D.Lo ((b.A+r)^(2^j)-b.A^(2^j)-r^(2^j)) (b.t*2^j+1) := by
      by_cases jp : 0<j
      · obtain ⟨v,ev⟩ := two_terms b.A r jp
        have ep := D.ep
        have lr : D.Lo r b.t := hr.combine b.et.lo (by ring) (by omega) le_rfl
        have lp : 0<b.t*2^(j-1) := Nat.mul_pos b.tp (Nat.pow_pos (by decide))
        exact (D.at_two.lo.mul ((lr.left b.A).pow (2^(j-1)))).combine
          ((D.at_two.lo.mul D.at_two.lo).right v) (by linear_combination -ev)
          (by omega) (by omega)
      · rw [show j=0 by omega,pow_zero,pow_one,pow_one,pow_one,add_sub_cancel_left,sub_self]
        exact D.lzero _
    unfold r at l p
    rw [add_sub_cancel] at l
    exact l.sclose p le_rfl le_rfl
  exact ⟨h,(b.et.pow _).transfer h (by omega)⟩

theorem Window.aligned (w : Window b) (od : Odd d)
    (cx : D.rd x^3=1) (cy : D.rd y^3=1)
    (ex : D.lf (D.rd x)^d=b.A) (en : D.lf (D.rd x)^(2^w.i*n)=b.B^(2^w.i))
    (zd : 1+x^(2^w.i*d)+y^(2^w.i*d)=0) (zn : 1+x^(2^w.i*n)+y^(2^w.i*n)=0)
    (np : 0<n) (dv : 4 ∣ n) (e : D.Lo (b.T^(2^w.i)+w.s^2) D.e) (de : 3*w.d=2*D.e) :
    Aligned D (x^(2^w.i)) (y^(2^w.i)) d n w.d 2 := by
  obtain ⟨h,et⟩ := b.raised od (w.level le_rfl).le ex
  rw [w.hd] at h et
  rw [pow_mul,pow_mul] at zd zn
  refine ⟨⟨od,by rw [map_pow,pow_right_comm,cx,one_pow],
    by rw [map_pow,pow_right_comm,cy,one_pow], zd,zn,w.dp,et,.inr (.inr ⟨de,?_,dv,np⟩)⟩,de,?_⟩
  · intro eq
    have e' := congrArg D.lf eq
    rw [b.transform _ ex,map_pow D.rd,map_pow D.lf,map_pow D.lf,←pow_mul,en] at e'
    exact (b.pair.pair_pow w.i).sep (congrArg D.rd e'.symm)
  let M := (x^(2^w.i))^d - D.lf (D.rd (x^(2^w.i))^d)
  let V := b.T^(2^w.i)
  have l : D.Lo (M^2+M*V+V^2) (w.d*2) :=
    ((et.lo.pow 2).add ((et.lo.mul w.tq.lo).down (by omega))).add (w.tq.lo.pow 2)
  exact (h.mul l).combine (w.cube e de) (by unfold M V;ring) (by omega) le_rfl

end MSW.Place.Cyclo
