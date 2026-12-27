module

public import MSW.ZCycloBase

/-!
Low powers of two in a signed degree `2^j*d`. The comparison with an odd
degree `m` uses the positive gap `|m-d|`, keeping track of both orientations.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T u A : R} {m d : ℤ} {i t h j n : ℕ}

omit [CharP k 2] in
theorem field_qmul (a : k) (j : ℕ) (m : ℤ) :
    a^((2:ℤ)^j*m)=(a^m)^(2^j) := by
  simpa using field_nmul a (2^j) m

theorem low_pair (D : Place R k) (cx : (D.rd x^(2^j*d))^3=1) (cy : (D.rd y^(2^j*d))^3=1)
    (z : 1+x^(2^j*d)+y^(2^j*d) = 0) :
    Pair D (D.lf (D.rd x)^d) (D.lf (D.rd y)^d) := by
  let a := D.rd x^d
  let b := D.rd y^d
  have inj (u v : k) (h : u^(2^j) = v^(2^j)) : u = v := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n:=2^j)
    rw [sub_pow_expChar_pow,h,sub_self]
  have ca : a^3=1 := by
    apply inj
    unfold a
    rw [pow_right_comm,←field_qmul,one_pow]
    exact cx
  have cb : b^3=1 := by
    apply inj
    unfold b
    rw [pow_right_comm,←field_qmul,one_pow]
    exact cy
  have e : 1+a+b=0 := by
    apply inj
    unfold a b
    rw [add_pow_expChar_pow,add_pow_expChar_pow,←field_qmul,←field_qmul,one_pow,
      zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))]
    exact reduction D z
  have na := nonzero ca
  have nb := nonzero cb
  have qa : 1+a+a^2=0 := by
    apply (mul_eq_zero.mp (show (a-1)*(1+a+a^2)=0 by linear_combination ca)).resolve_left
    intro he
    rw [sub_eq_zero.mp he,CharTwo.add_self_eq_zero,zero_add] at e
    exact nb e
  have a2 : a^2=b := by linear_combination qa-e
  have b2 : b^2=a := by rw [←a2]; linear_combination a*ca
  have ab : a*b=1 := by rw [←a2,←pow_succ',ca]
  have sep : a ≠ b := by
    intro he
    rw [he,add_assoc,CharTwo.add_self_eq_zero,add_zero] at e
    exact one_ne_zero e
  rw [←D.lf_zp,←D.lf_zp]
  change Pair D (D.lf a) (D.lf b)
  refine ⟨?_,by rw [←map_pow,a2], by rw [←map_pow,b2], by rw [←map_mul,ab,map_one],
    by simpa,by simpa,by simpa⟩
  have h₃ : (D.lf a)^3=1 := by rw [←map_pow,ca,map_one]
  have ne : D.lf a ≠ 1 := by
    intro h
    rw [←D.rd_lf a,h,map_one,CharTwo.add_self_eq_zero,zero_add] at e
    exact nb e
  rw [←a2,map_pow D.lf a 2]
  exact (mul_eq_zero.mp (show (D.lf a-1)*(1+D.lf a+(D.lf a)^2)=0 by linear_combination h₃)).resolve_left
    (sub_ne_zero.mpr ne)

section
variable (b : Base D x y m)

theorem Base.leading (od : Odd d) :
    D.Lo (b.u^d-1-b.B*b.T) (min (D.e+b.t) (2*b.t)) ∧
    D.Lo (b.v^d-1-(-b.A)*b.T) (min (D.e+b.t) (2*b.t)) := by
  have eu : b.u^m-1=b.B*b.T := by rw [b.xu];ring
  have ev : b.v^m-1=(-b.A)*b.T := by rw [b.yv];ring
  rw [←eu,←ev]
  exact ⟨principal_pow D b.ru b.om ((b.et.lo.left _).as_eq eu.symm) od,
    principal_pow D b.rv b.om ((b.et.lo.left _).as_eq ev.symm) od⟩

theorem Base.same (od : Odd d) (pj : 0 < j) (le : b.t*2^j ≤ D.e)
    (pair : Pair D (D.lf (D.rd x)^d) (D.lf (D.rd y)^d))
    (z : 1+x^(2^j*d)+y^(2^j*d) = 0) :
    D.lf (D.rd x)^d = b.A ∧ D.lf (D.rd y)^d = b.B := by
  rcases b.pair.compare pair with e|⟨ex,ey⟩
  · exact e
  exfalso
  obtain ⟨a,c⟩ := b.leading od
  have u := leading_even b.et b.tp a pj le
  have v := leading_even b.et b.tp c pj le
  have pe : Even (2^j) := even_iff_two_dvd.mpr (dvd_pow_self 2 pj.ne')
  rw [add_sub_cancel] at u
  rw [add_sub_cancel,pe.neg_pow] at v
  have p := b.pair.pair_pow j
  have xx : x^d = b.B*b.u^d := by conv => lhs; rw [b.ex,zp_mul,ex]
  have yy : y^d = b.A*b.v^d := by conv => lhs; rw [b.ey,zp_mul,ey]
  rw [qmul',qmul',xx,yy,mul_pow,mul_pow] at z
  have key : D.Lo (b.T^(2^j)) (b.t*2^j+1) := by
    apply (u.left (b.B^(2^j))).combine (v.left (b.A^(2^j))) _ le_rfl le_rfl
    linear_combination z - p.sum - b.T^(2^j)*(p.sq+p.sq'+p.sum)
  have := (b.et.pow _).le key
  omega

theorem Base.exact (od : Odd d) (pj : 0 < j) (le : b.t*2^j ≤ D.e)
    (ex : D.lf (D.rd x)^d = b.A) (ey : D.lf (D.rd y)^d = b.B)
    (z : 1+x^(2^j*d)+y^(2^j*d) = 0) :
    D.Ex ((1+x^d+y^d)^(2^j)) (D.e+b.t*2^(j-1)) := by
  have xx : x^d = b.A*b.u^d := by conv => lhs; rw [b.ex,zp_mul,ex]
  have yy : y^d = b.B*b.v^d := by conv => lhs; rw [b.ey,zp_mul,ey]
  let r := x^d-b.A
  let w := y^d-b.B
  obtain ⟨ur,uw⟩ := b.leading od
  have hr := (ur.left b.A).as_eq (b:=r-b.T)
    (by unfold r; rw [xx];linear_combination -b.T*b.pair.prod)
  have hw := (uw.left b.B).as_eq (b:=w-(-1)*b.T)
    (by unfold w; rw [yy];linear_combination b.T*b.pair.prod)
  have e : 1+(b.A+r)^(2^j)+(b.B+w)^(2^j)=0 := by
    unfold r w
    rw [add_sub_cancel,add_sub_cancel]
    rw [qmul',qmul'] at z
    exact z
  exact (exact_low b.et b.tp pj le b.pair hr hw e).as_eq
    (by congr 1;unfold r w;linear_combination -b.pair.sum)

end

/-- Orientation of a nonzero difference, divided by its power of two. -/
def Gap (m d : ℤ) (i h : ℕ) := d = m+((2^i*h : ℕ):ℤ) ∨ m = d+((2^i*h : ℕ):ℤ)

theorem gap (om : Odd m) (od : Odd d) (ne : m ≠ d) :
    ∃ i h, 0 < i ∧ Odd h ∧ Gap m d i h := by
  let n := (m-d).natAbs
  obtain ⟨i,h,hh,eh⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by unfold n; omega : n ≠ 0) 2 (by decide)
  rw [Int.odd_iff] at om od
  have ip : 0 < i := by
    by_contra! e
    rw [show i=0 by omega,pow_zero,one_mul] at eh
    unfold n at eh
    omega
  exact ⟨i,h,ip,Nat.odd_iff.mpr (by omega),by unfold Gap; unfold n at eh; omega⟩

theorem delta (et : D.Ex T t) (ru : D.rd u=1) (om : Odd m) (oh : Odd h)
    (um : u^m=1+A*T) (g : Gap m d i h) :
    D.Lo (u^d-u^m-u^m*A^(2^i)*T^(2^i)) (min D.e (2*(t*2^i))) := by
  have hu : D.Lo (u^m-1) t := (et.lo.left A).as_eq (by linear_combination -um)
  have e := principal_pow D ru om hu (show Odd (h:ℤ) by exact_mod_cast oh)
  rw [zp_nat] at e
  have f := powers_congr D i e
  have ww : D.Lo (u^(2^i*h)-1-A^(2^i)*T^(2^i)) (min D.e (2*(t*2^i))) := by
    apply D.vanish.mp
    let N := min D.e (2*(t*2^i))
    by_cases hn : N=0
    · change D.tr N _=0; rw [hn]; exact (D.low _).vanish
    have := D.second_char (show 0 < N by omega) (min_le_left _ _)
    have hq : N ≤ min D.e (min (D.e+t) (2*t)*2^i) := by
      have a : 0 < 2^i := Nat.pow_pos (by decide)
      rcases le_total D.e t with lt|lt
      · have h' := Nat.le_mul_of_pos_right (D.e+t) a
        unfold N; rw [min_eq_left (show D.e+t≤2*t by omega)];omega
      · unfold N; rw [min_eq_right (show 2*t≤D.e+t by omega), mul_assoc]
    have eq := (f.down hq).eq
    rw [um,add_sub_cancel_left,map_pow,map_sub,map_one,sub_pow_expChar_pow,one_pow,←map_pow] at eq
    rw [mul_comm (2^i),pow_mul,←mul_pow,map_sub,map_sub,map_one,eq,sub_self]
  have low : D.Lo (u^(2^i*h)-1) (min D.e (t*2^i)) :=
    ww.combine ((et.lo.pow (2^i)).left (A^(2^i))) (by ring) (by omega) (by omega)
  rcases g with g|g
  · rw [g,zp_add (principal ru),zp_nat]
    exact (ww.left (u^m)).as_eq (by ring)
  · have g' : u^m=u^d*u^(2^i*h) := by rw [g,zp_add (principal ru),zp_nat]
    have w := (low.pow 2).right (u^d)
    have z : D.Lo ((u^d-u^m)-u^m*(u^(2^i*h)-1)) (min D.e (2*(t*2^i))) := by
      apply w.neg.combine ((D.at_two.lo.right ((u^(2^i*h)-1)*u^d)).neg) _
        (by omega) (by omega)
      rw [g'];ring
    exact z.combine (ww.left (u^m)) (by ring) le_rfl le_rfl

variable (b : Base D x y m)

theorem Base.delta (oh : Odd h) (ip : 0 < i) (g : Gap m d i h)
    (ex : D.lf (D.rd x)^d = b.A) (ey : D.lf (D.rd y)^d = b.B) :
    D.Lo ((1+x^d+y^d) -
      ((b.A+b.T)*b.B^(2^i)+(b.B-b.T)*b.A^(2^i))*b.T^(2^i))
        (min D.e (2*(b.t*2^i))) := by
  have u := ZCyclo.delta b.et b.ru b.om oh b.xu g
  have v := ZCyclo.delta b.et b.rv b.om oh
    (show b.v^m=1+(-b.A)*b.T by rw [b.yv];ring) g
  rw [(even_iff_two_dvd.mpr (dvd_pow_self 2 ip.ne')).neg_pow] at v
  have xx : x^d = b.A*b.u^d := by conv => lhs;rw [b.ex,zp_mul,ex]
  have yy : y^d = b.B*b.v^d := by conv => lhs;rw [b.ey,zp_mul,ey]
  apply ((u.left b.A).add (v.left b.B)).as_eq
  rw [xx,yy,b.xu,b.yv]
  linear_combination -b.pair.sum + b.T*b.T^(2^i)*(b.A^(2^i)-b.B^(2^i))*b.pair.prod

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

theorem no_dyadic (D : Place R k) {x y : R} {m d : ℤ} {t i j : ℕ}
    (om : Odd m) (od : Odd d) (jp : 0 < j) (ji : j < i)
    (cm : (D.rd x^m)^3 = 1) (dm : (D.rd y^m)^3 = 1)
    (cn : (D.rd x^(2^j*d))^3 = 1) (dn : (D.rd y^(2^j*d))^3 = 1)
    (zm : ZS x y m = 0) (zn : ZS x y (2^j*d)=0)
    (et : D.Ex (x^m-D.lf (D.rd x^m)) t) (eq : t*2^i=D.e) : False := by
  rw [D.lf_zp] at et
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

end MSW.Place.ZCyclo
