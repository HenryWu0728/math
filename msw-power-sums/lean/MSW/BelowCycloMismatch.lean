module

public import MSW.BelowCycloCompare

@[expose] public section

/-! The incompatible corrections for one low even index and one odd gap. -/
noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T A B P Q u v X Y : R} {j t m d i h n r l N : ℕ}
variable {b : Base D x y m} {w : Window b}

theorem Second.no_long (s : Second w n) (oh : Odd h) (g : Gap m d w.i h)
    (ex : D.lf (D.rd x)^d=b.A) (ey : D.lf (D.rd y)^d=b.B)
    (z : 1+x^(2*d)+y^(2*d)=0) (ev : 2 ∣ s.r) : False := by
  have f := (s.low_high oh g ex ey z).vanish
  have e := (s.main 0 (by omega) (by omega)).vanish
  rw [add_zero,digit,ite_eq_right (by omega),one_mul] at e
  simp only [map_add,map_mul,map_one,map_pow] at e f
  have g : D.Lo (b.T^(2^w.i)*(1+b.T^2+w.s*b.T^2)) D.e := by
    apply D.vanish.mp
    simp only [map_add,map_mul,map_one,map_pow]
    grind
  have h : D.rd (1+b.T^2+w.s*b.T^2) ≠ 0 := by simp [b.et.lo.red b.tp]
  exact w.de.not_ge ((w.tq.scale_right h).le g)

theorem low_change (et : D.Ex T t) (om : Odd m) (oh : Odd h) (ru : D.rd u=1)
    (um : u^m=1+A*T) (jl : t*2^j=l) (lt : 2*t ≤ l) (tp : 0<t) (te : 2*l+t=D.e)
    (eq : Y=X*(u^(2^j*2))^h ∨ X=Y*(u^(2^j*2))^h) :
    D.Lo (Y-X-X*(A^(2^j*2)*T^(2^j*2)+2*A^(2^j)*T^(2^j))) (D.e+l+1) := by
  let Z := A^(2^j*2)*T^(2^j*2)+2*A^(2^j)*T^(2^j)
  have lz : D.Lo Z (2*l) :=
    (((et.lo.pow (2^j*2)).left (A^(2^j*2))).down (by rw [←mul_assoc,jl]; omega)).add
      (((D.at_two.lo.right (A^(2^j))).mul (et.lo.pow (2^j))).down (by omega))
  apply deformation om oh (show D.rd (u^(2^j*2))=1 by simp [ru]) lz
    (by omega) (by omega) _ (by omega) eq
  obtain ⟨a,ea⟩ := two_terms 1 (A*T) (Nat.succ_pos j)
  rw [pow_right_comm, um]
  rw [Nat.succ_sub_one,pow_succ 2,one_pow,one_mul,mul_pow,mul_pow A T] at ea
  exact (((D.at_two.lo.mul D.at_two.lo).right a).down (by omega : D.e+l+1≤_)).as_eq
    (by unfold Z;linear_combination -ea)

omit [CharP k 2] in
theorem change_square (et : D.Ex T t) (eu : D.Ex u l) (lt : 2*t ≤ l) (tp : 0<t)
    (te : 2*l+t=D.e) (pair : Pair D A B) :
    D.Lo ((A+T)^2*(A*u^2+2*B*u)+(B-T)^2*(B*u^2+2*A*u) -
       (2*u-T^2*u^2)) (D.e+l+1) := by
  have h₁ : D.Lo (2*u^2*(1+B*T-A*T)) (D.e+l+1) :=
    ((D.at_two.lo.mul (eu.lo.pow 2)).right _).down (by omega)
  have h₂ : D.Lo (2*T^2*u) (D.e+l+1) :=
    ((D.at_two.lo.mul (et.lo.pow 2)).mul eu.lo).down (by omega)
  have h₃ : D.Lo (2*2*u) (D.e+l+1) :=
    ((D.at_two.lo.mul D.at_two.lo).mul eu.lo).down (by omega)
  apply (h₁.sub h₂).sub h₃ |>.as_eq
  linear_combination
    (-A*u^2-2*B*u-2*T*u^2)*pair.sq +
    (-B*u^2-2*A*u+2*T*u^2)*pair.sq' +
    (-2*u^2+2*u)*pair.prod +
    (-T^2*u^2-2*T^2*u+2*u)*pair.sum - 2*u*(pair.sq+pair.sq'+pair.prod+2*pair.sum)

theorem Second.no_short (s : Second w n) (oh : Odd h) (g : Gap m d j h)
    (ij : w.i=j+1) (pj : 0 < j) (ee : D.e=w.d+b.t)
    (ex : D.lf (D.rd x)^d=b.A) (ey : D.lf (D.rd y)^d=b.B)
    (z : 1+x^(2*d)+y^(2*d)=0) : False := by
  let l := b.t*2^j
  have tp := b.tp
  have lt : 2*b.t ≤ l := by
    rw [mul_comm 2];exact Nat.mul_le_mul_left _ (Below.succPow pj)
  have te : 2*l=w.d := by unfold l;rw [←w.hd,ij,pow_succ];ring
  have le : 2*l+b.t=D.e := by omega
  obtain ⟨xm,ym,xd,yd⟩ := b.coordinates ex ey
  have tx := low_change b.et b.om oh b.ru b.xu rfl lt tp le (low_eq g xm xd)
  have ty := low_change b.et b.om oh b.rv
    (show b.v^m=1+(-b.A)*b.T by rw [b.yv];ring) rfl lt tp le (low_eq g ym yd)
  have pe : Even (2^j) := even_iff_two_dvd.mpr (dvd_pow_self 2 pj.ne')
  have ra := s.ra
  have rb := s.rb
  rw [ij,pow_succ 2 j] at ra rb
  have a : b.A^(2^j)=b.A := by
    rcases b.pair.pow j with ⟨a,_⟩ | ⟨a,_⟩
    · exact a
    rw [pow_mul,a,b.pair.sq'] at rb
    exact (b.pair.sep (congrArg D.rd rb)).elim
  have c : b.B^(2^j)=b.B := by rw [←b.pair.sq,pow_right_comm,a]
  rw [ra,c,mul_comm 2 m,pow_mul x m,b.tx] at tx
  rw [pow_mul (-b.A),pe.neg_pow,←pow_mul,rb,a,mul_comm 2 m,pow_mul y m,b.ty] at ty
  let U := b.T^(2^j)
  let V := b.T^(2^w.i)
  have uv : U^2=V := by unfold U V;rw [ij,pow_succ 2 j,pow_mul]
  have u : D.Ex U l := b.et.pow _
  have sq := change_square b.et u lt tp le b.pair
  rw [pow_mul b.T] at tx ty
  have l₁ : D.Lo (2*((b.A-b.B)*b.T+b.T^2)+2*U-b.T^2*V) (D.e+l+1) := by
    rw [←uv]
    apply ((tx.add ty).add sq).neg.as_eq
    unfold U
    linear_combination -z+(b.A+b.B-1)*b.pair.sum-2*b.pair.prod
  have l₂ : D.Lo (2*(b.T+b.T^2)+2*U-b.T^2*V) (D.e+l+1) := by
    apply l₁.combine (((D.at_two.lo.mul D.at_two.lo).mul b.et.lo).left (-b.A)) _ le_rfl
      (by omega)
    linear_combination -2*b.T*b.pair.sum
  have j2 : 2 ≤ j := by
    by_contra! hj
    rw [show j=1 by omega,pow_one,b.pair.sq] at a
    exact b.pair.sep (congrArg D.rd a.symm)
  have lt4 : 4*b.t ≤ l := by
    rw [mul_comm 4];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) j2)
  have hm := s.main l (by omega) (by omega)
  have c₂ : D.Lo ((1+b.T)*V+b.T*w.s) (l*3+1) := by
    exact hm.combine (((w.ls.lo.pow 2).left ((1+b.T)*digit R s.r)).neg)
      (by unfold V;ring) (by omega) (by omega)
  have c₃ : D.Lo ((1+b.T)*V-b.T*w.s) (l*3+1) :=
    c₂.combine (((D.at_two.lo.mul b.et.lo).mul w.ls.lo).neg) (by ring) le_rfl (by omega)
  have es : V^2=2*w.s := w.es
  have low : D.Lo (2*U*V) (D.e+l+w.d+1) := by
    apply (l₂.mul w.tq.lo).combine (((D.at_two.lo.mul b.et.lo).mul c₃).neg) _
      (by omega) (by omega)
    change (2*(b.T+b.T^2)+2*U-b.T^2*V)*V + -(2*b.T*((1+b.T)*V-b.T*w.s))=_
    linear_combination -b.T^2*es
  have := ((D.at_two.mul u).mul w.tq).le low
  omega

end MSW.Place.Cyclo
