module

public import MSW.BelowCycloDifference

@[expose] public section

/-! A low even equation forces an odd multiple of the preceding power of
two as reciprocal depth. This also excludes every dyadic reciprocal depth. -/
noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T A B r w : R} {j t m d i h n : ℕ}

theorem Base.order (b : Base D x y m) (oh : Odd h) (ip : 0 < i) (g : Gap m d i h)
    (ex : D.lf (D.rd x)^d = b.A) (ey : D.lf (D.rd y)^d = b.B)
    (ef : D.Ex (1+x^d+y^d) n) (ne : n < D.e) (te : b.t < D.e) :
    (b.A^(2^i) = b.B ∧ n = b.t*2^i) ∨ (b.A^(2^i) = b.A ∧ n = b.t*2^i+b.t) := by
  have delta := b.delta oh ip g ex ey
  have tp := b.tp
  have ii : 2 ≤ 2^i := Below.succPow ip
  have it : b.t < b.t*2^i := by nlinarith
  have rt : D.rd b.T = 0 := b.et.lo.red tp
  have etq := b.et.pow (2^i)
  rcases b.pair.pow i with ⟨pa,pb⟩|⟨pa,pb⟩
  · right
    refine ⟨pa,?_⟩
    rw [pa,pb] at delta
    let C := (b.A+b.T)*b.B+(b.B-b.T)*b.A
    have et : D.Ex C b.t := by
      have sn : D.rd (b.B-b.A) ≠ 0 := by rw [map_sub];exact sub_ne_zero.mpr b.pair.sep.symm
      apply (b.et.scale sn).transfer _ (show b.t < D.e by omega)
      exact (D.at_two.lo.right (b.A*b.B)).as_eq (by unfold C;ring)
    have e := etq.mul et
    have e' : D.Ex (C*b.T^(2^i)) (b.t*2^i+b.t) := e.as_eq (mul_comm _ _)
    by_cases hn : b.t*2^i+b.t < D.e
    · exact (e'.transfer delta (by omega)).unique ef |>.symm
    exact ef.tie_sub e' delta (by omega)
  · left
    refine ⟨pa,?_⟩
    rw [pa,pb] at delta
    have un : D.rd ((b.A+b.T)*b.A+(b.B-b.T)*b.B) ≠ 0 := by
      have e := congrArg D.rd b.pair.sum
      rw [map_add,map_add,map_one,map_zero] at e
      rw [map_add,map_mul,map_add,rt,add_zero,map_mul,map_sub,rt,sub_zero,
        ←map_mul,←map_mul,←sq,←sq,b.pair.sq,b.pair.sq']
      intro h
      apply one_ne_zero (α:=k)
      linear_combination e-h
    have e := etq.scale un
    by_cases hn : b.t*2^i < D.e
    · exact (e.transfer delta (by omega)).unique ef |>.symm
    exact ef.tie_sub e delta (by omega)

theorem Base.low (b : Base D x y m) (od : Odd d) (pj : 0 < j) (le : b.t*2^j ≤ D.e)
    (pair : Pair D (D.lf (D.rd x)^d) (D.lf (D.rd y)^d))
    (z : 1+x^(2^j*d)+y^(2^j*d) = 0) :
    D.lf (D.rd x)^d = b.A ∧ D.lf (D.rd y)^d = b.B ∧
      ∃ i h : ℕ, 0 < i ∧ Odd h ∧ Gap m d i h ∧
        ((b.A^(2^i) = b.B ∧ D.e = b.t*2^(j-1)*(2*2^i-1)) ∨
         (b.A^(2^i) = b.A ∧ D.e = b.t*2^(j-1)*(2*2^i+1))) := by
  obtain ⟨ex,ey⟩ := b.same od pj le pair z
  have e := b.exact od pj le ex ey z
  have nn : 1+x^d+y^d ≠ 0 := by
    intro g
    apply e.ne
    rw [g,zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))]
  obtain ⟨n,ef⟩ := D.at_some nn
  have nv := (ef.pow (2^j)).unique e
  let q := 2^(j-1)
  have jq : 2^j = q*2 := by unfold q;rw [←pow_succ,Nat.sub_add_cancel pj]
  rw [jq,←mul_assoc] at le nv
  have qp : 0 < q := Nat.pow_pos (by decide)
  have ne : n < D.e := by
    have := Nat.le_mul_of_pos_right n qp
    have := D.ep
    change n*q*2 = D.e+b.t*q at nv
    omega
  have md : m ≠ d := by
    rintro rfl
    apply nn
    rw [b.tx,b.ty]
    linear_combination b.pair.sum
  obtain ⟨i,h,ip,oh,g⟩ := gap b.om od md
  refine ⟨ex,ey,i,h,ip,oh,g,?_⟩
  rcases b.order oh ip g ex ey ef ne (by have := b.tp;have := Nat.le_mul_of_pos_right b.t qp;omega) with ⟨pa,en⟩|⟨pa,en⟩
  · left
    refine ⟨pa,?_⟩
    rw [en] at nv
    rw [Nat.mul_sub,Nat.mul_one]
    change b.t*2^i*q*2 = D.e+b.t*q at nv
    rw [show b.t*2^i*q*2 = b.t*q*(2*2^i) by ring] at nv
    exact (Nat.sub_eq_of_eq_add nv).symm
  · right
    refine ⟨pa,?_⟩
    rw [en] at nv
    change (b.t*2^i+b.t)*q*2 = D.e+b.t*q at nv
    rw [show (b.t*2^i+b.t)*q*2 = b.t*q*(2*2^i+1)+b.t*q by ring] at nv
    exact (Nat.add_right_cancel nv).symm

theorem Base.low_odd (b : Base D x y m) (od : Odd d) (pj : 0 < j) (le : b.t*2^j ≤ D.e)
    (cx : (D.rd x^(2^j*d))^3=1) (cy : (D.rd y^(2^j*d))^3=1)
    (z : 1+x^(2^j*d)+y^(2^j*d) = 0) :
    ∃ r : ℕ, Odd r ∧ 3 ≤ r ∧ D.e = b.t*2^(j-1)*r := by
  obtain ⟨_,_,i,_,hi,_,_,g⟩ := b.low od pj le (low_pair D cx cy z) z
  have ii := Below.succPow hi
  rcases g with ⟨_,g⟩|⟨_,g⟩
  · exact ⟨_,Nat.odd_iff.mpr (by omega),by omega,g⟩
  · exact ⟨_,Nat.odd_iff.mpr (by omega),by omega,g⟩

theorem no_dyadic (D : Place R k) {x y : R} {m d t i j : ℕ}
    (om : Odd m) (od : Odd d) (jp : 0 < j) (ji : j < i)
    (cm : (D.rd x^m)^3 = 1) (dm : (D.rd y^m)^3 = 1)
    (cn : (D.rd x^(2^j*d))^3 = 1) (dn : (D.rd y^(2^j*d))^3 = 1)
    (zm : S x y m = 0) (zn : S x y (2^j*d)=0)
    (et : D.Ex (x^m-D.lf (D.rd x^m)) t) (eq : t*2^i=D.e) : False := by
  rw [map_pow D.lf] at et
  obtain ⟨b⟩ := base_at D om cm dm zm et.ne
  have te : b.t=t := b.et.unique (et.as_eq (by rw [b.a,b.tx];ring))
  have le : b.t*2^j ≤ D.e := by
    rw [te,←eq]
    exact Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide) ji.le)
  obtain ⟨r,or',_,re⟩ := b.low_odd od jp le cn dn zn
  rw [←eq,←te,show 2^i = 2^(j-1)*2^(i-(j-1)) by rw [←pow_add,Nat.add_sub_of_le (by omega)],
    ←mul_assoc] at re
  have r2 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos b.tp (Nat.pow_pos (by decide))) re
  rw [←r2] at or'
  exact Nat.not_even_iff_odd.mpr or' (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))

end MSW.Place.Cyclo
