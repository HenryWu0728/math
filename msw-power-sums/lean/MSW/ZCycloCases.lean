module

public import MSW.ZCycloOdd

/-!
The two parity patterns give a common local shape. For two even degrees,
exclude both degrees lying on the same side of the threshold, then raise the
coordinates by the lower power of two.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k}
variable {x y : R} {j t i : ℕ} {m d h n r l : ℤ}
variable {b : Base D x y m} {w : Window b}

theorem Window.factor (ij : w.i<j) (od : Odd d) :
    ∃ r : ℤ, r≠0 ∧ 2^j*d=2^w.i*2*r := by
  obtain ⟨r,er⟩ := (pow_dvd_pow (2:ℤ) (show w.i+1≤j by omega)).trans (dvd_mul_right (2^j) d)
  rw [pow_succ] at er
  have np := mul_ne_zero (pow_ne_zero j (by decide : (2:ℤ)≠0)) (odd_ne od)
  exact ⟨r,fun e => np (by rw [er,e,mul_zero]),er⟩

theorem Base.transform (b : Base D x y m) (j : ℕ)
    (ex : D.lf (D.rd x)^d=b.A) :
    D.lf (D.rd (x^(2^j))^d)=b.A^(2^j) := by
  rw [map_pow D.rd,←field_comm,map_pow D.lf,D.lf_zp,ex]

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
  have xp : x^d = b.A*b.u^d := by conv => lhs;rw [b.ex,zp_mul,ex]
  let r := x^d-b.A
  have hr := ((b.leading od).1.left b.A).as_eq (b:=r-b.T)
    (by unfold r;rw [xp];linear_combination -b.T*b.pair.prod)
  have h : D.Lo ((x^(2^j))^d - D.lf (D.rd (x^(2^j))^d) - b.T^(2^j)) (b.t*2^j+1) := by
    rw [b.transform j ex,←zp_comm x d]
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
    (np : n≠0) (dv : 4 ∣ n) (e : D.Lo (b.T^(2^w.i)+w.s^2) D.e) (de : 3*w.d=2*D.e) :
    Aligned D (x^(2^w.i)) (y^(2^w.i)) d n w.d 2 := by
  obtain ⟨h,et⟩ := b.raised od (w.level le_rfl).le ex
  rw [w.hd] at h et
  rw [qmul,qmul] at zd zn
  refine ⟨⟨od,by rw [map_pow,pow_right_comm,cx,one_pow],
    by rw [map_pow,pow_right_comm,cy,one_pow], zd,zn,w.dp,et,.inr (.inr ⟨de,?_,dv,np⟩)⟩,de,?_⟩
  · intro eq
    have e' := congrArg D.lf eq
    rw [b.transform _ ex,map_pow D.rd,D.lf_zp,map_pow D.lf,←qmul,en] at e'
    exact (b.pair.pair_pow w.i).sep (congrArg D.rd e'.symm)
  let M := (x^(2^w.i))^d - D.lf (D.rd (x^(2^w.i))^d)
  let V := b.T^(2^w.i)
  have l : D.Lo (M^2+M*V+V^2) (w.d*2) :=
    ((et.lo.pow 2).add ((et.lo.mul w.tq.lo).down (by omega))).add (w.tq.lo.pow 2)
  exact (h.mul l).combine (w.cube e de) (by unfold M V;ring) (by omega) le_rfl

variable [CharZero R] [PerfectRing k 2]

theorem odd_edge (b : Base D x y m) (cx : D.rd x^3=1) (cy : D.rd y^3=1)
    (on' : Odd n) (mn : m<n) (zn : 1+x^n+y^n=0)
    (jp : 0 < j) (od : Odd d) (zd : 1+x^(2^j*d)+y^(2^j*d)=0) :
    Aligned D x y m n b.t 1 := by
  have pp := cyclo_pair D cx cy zd
  have np := mul_ne_zero (pow_ne_zero j (by decide : (2:ℤ)≠0)) (odd_ne od)
  obtain ⟨w⟩ := window b (b.lowest np (dvd_mul_of_dvd_left (dvd_pow_self 2 jp.ne') _) pp zd)
  obtain ⟨s⟩ := second w on' mn (cyclo_pair D cx cy zn) zn
  have key : w.i=1 ∧ Odd s.r := by
    by_cases l : j ≤ w.i
    · exact s.low od jp (w.level l).le (low_pair D
        (by rw [field_comm,cx,one_zpow]) (by rw [field_comm,cy,one_zpow]) zd) zd
    obtain ⟨r,rp,er⟩ := w.factor (by omega : w.i<j) od
    rw [er] at pp zd
    obtain ⟨_,_,_,e,de⟩ := w.even rp pp zd
    exact s.high e de
  exact s.aligned key.1 key.2 cx cy zn

theorem not_both_low (b : Base D x y m) (cx : D.rd x^3=1) (cy : D.rd y^3=1)
    (jp : 0 < j) (od : Odd d) (oh : Odd h) (dh : d<h)
    (zd : 1+x^(2^j*d)+y^(2^j*d)=0) (zh : 1+x^(2^j*h)+y^(2^j*h)=0)
    (le : b.t*2^j < D.e) : False := by
  have cd : (D.rd x^(2^j*d))^3=1 := by rw [field_comm,cx,one_zpow]
  have dd : (D.rd y^(2^j*d))^3=1 := by rw [field_comm,cy,one_zpow]
  obtain ⟨r,oa,_,er⟩ := b.low_odd od jp le.le cd dd zd
  obtain ⟨ex,_,_⟩ := b.low od jp le.le (low_pair D cd dd zd) zd
  obtain ⟨_,et⟩ := b.raised od le.le ex
  rw [qmul x,qmul y] at zd zh
  have c : D.rd (x^(2^j))^3=1 := by rw [map_pow,pow_right_comm,cx,one_pow]
  have c' : D.rd (y^(2^j))^3=1 := by rw [map_pow,pow_right_comm,cy,one_pow]
  have ue := et.ne
  rw [D.lf_zp] at ue
  obtain ⟨a⟩ := base_at D od (by rw [field_comm,c,one_zpow])
    (by rw [field_comm,c',one_zpow]) zd ue
  have e := et.unique (a.et.as_eq a.et'.symm)
  obtain ⟨v⟩ := window a (by omega)
  obtain ⟨s⟩ := second v oh dh (cyclo_pair D c c' zh) zh
  obtain ⟨k,_,ek⟩ := s.depth_odd
  rw [←e,show 2^j=2^(j-1)*2 by rw [←pow_succ,Nat.sub_add_cancel jp],←mul_assoc,mul_assoc] at ek
  have re : r=2*k := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos b.tp (Nat.pow_pos (by decide))) (er.symm.trans ek)
  rw [Nat.odd_iff] at oa
  omega

omit [PerfectRing k 2] in
theorem not_both_high (w : Window b) (cx : D.rd x^3=1) (cy : D.rd y^3=1)
    (nt : ∀ j : ℕ, 0 < j → x^j=1 → y^j=1 → False)
    (rp : r≠0) (lp : l≠0) (rl : r≠l)
    (zr : 1+x^(2^w.i*2*r)+y^(2^w.i*2*r)=0) (zl : 1+x^(2^w.i*2*l)+y^(2^w.i*2*l)=0) :
    False := by
  obtain ⟨ar,br,_,_,de⟩ := w.even rp (cyclo_pair D cx cy zr) zr
  obtain ⟨al,bl,_,_,_⟩ := w.even lp (cyclo_pair D cx cy zl) zl
  obtain ⟨⟨u,eu,lu,_⟩,⟨v,ev,lv,_⟩⟩ := w.units (h:=0) (by omega) (by omega)
  have cv {k : ℤ} (a : D.lf (D.rd x)^(2^w.i*2*k)=b.B^(2^w.i))
      (c : D.lf (D.rd y)^(2^w.i*2*k)=b.A^(2^w.i)) (z : 1+x^(2^w.i*2*k)+y^(2^w.i*2*k)=0) :
      1+b.B^(2^w.i)*(1+2*u)^k+b.A^(2^w.i)*(1+2*v)^k=0 := by
    rw [←eu,←ev,←highmul b.u,←highmul b.v,←a,←c,←zp_mul,←zp_mul,←b.ex,←b.ey]
    exact z
  have pos : 0<2*w.d-D.e := by have := w.dp;omega
  obtain ⟨k,kp,ku,kv⟩ := double_high (b.pair.pair_pow w.i).swap (lu.red pos) (lv.red pos)
    rp lp rl (cv ar br zr) (cv al bl zl)
  rw [←eu,←pow_mul] at ku
  rw [←ev,←pow_mul] at kv
  let M := 2^w.i*2*k
  apply nt (M*3) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
    (by decide)) kp) (by decide))
  · rw [b.ex,mul_pow,pow_mul (D.lf _) M 3,pow_right_comm (D.lf _) M 3,←map_pow,cx,map_one,one_pow,pow_mul b.u,ku,one_pow,mul_one]
  · rw [b.ey,mul_pow,pow_mul (D.lf _) M 3,pow_right_comm (D.lf _) M 3,←map_pow,cy,map_one,one_pow,pow_mul b.v,kv,one_pow,mul_one]

theorem even_edge (b : Base D x y m) (cx : D.rd x^3=1) (cy : D.rd y^3=1)
    (nt : ∀ j : ℕ, 0 < j → x^j=1 → y^j=1 → False)
    (jp : 0 < j) (ji : j ≤ i) (od : Odd d) (oh : Odd h) (dh : 2^j*d≠2^i*h)
    (zd : 1+x^(2^j*d)+y^(2^j*d)=0) (zh : 1+x^(2^i*h)+y^(2^i*h)=0) :
    Aligned D (x^(2^j)) (y^(2^j)) d (2^(i-j)*h) (b.t*2^j) 2 := by
  have pp := cyclo_pair D cx cy zd
  have np := mul_ne_zero (pow_ne_zero j (by decide : (2:ℤ)≠0)) (odd_ne od)
  obtain ⟨w⟩ := window b (b.lowest np (dvd_mul_of_dvd_left (dvd_pow_self 2 jp.ne') _) pp zd)
  have dd : j ≤ w.i := by
    by_contra! lt
    obtain ⟨r,rp,rd⟩ := w.factor lt od
    obtain ⟨l,lp,lh⟩ := w.factor (lt.trans_le ji) oh
    rw [rd] at zd dh
    rw [lh] at zh dh
    exact not_both_high w cx cy nt rp lp (fun e => dh (by rw [e])) zd zh
  have cd : (D.rd x^(2^j*d))^3=1 := by rw [field_comm,cx,one_zpow]
  have dd' : (D.rd y^(2^j*d))^3=1 := by rw [field_comm,cy,one_zpow]
  obtain ⟨r,ro,_,er⟩ := b.low_odd od jp (w.level dd).le cd dd' zd
  have hh : w.i < i := by
    by_contra! lt
    obtain ⟨l,lo,_,el⟩ := b.low_odd oh (jp.trans_le ji) (w.level lt).le
      (by rw [field_comm,cx,one_zpow]) (by rw [field_comm,cy,one_zpow]) zh
    rw [mul_assoc] at er el
    have eq := odd_power_eq ro lo (Nat.eq_of_mul_eq_mul_left b.tp (er.symm.trans el))
    have eq' : i=j := by omega
    subst i
    rcases lt_trichotomy d h with lt|eq|lt
    · exact not_both_low b cx cy jp od oh lt zd zh (w.level dd)
    · exact dh (by rw [eq])
    · exact not_both_low b cx cy jp oh od lt zh zd (w.level dd)
  obtain ⟨k,kp,ek⟩ := w.factor hh oh
  rw [ek] at zh
  obtain ⟨en,_,ev,e,de⟩ := w.even kp (cyclo_pair D cx cy zh) zh
  have eq : w.i = j := by
    apply odd_power_eq (by decide : Odd 3) ro
    apply Nat.eq_of_mul_eq_mul_left b.tp
    rw [←mul_assoc,w.hd,show 2^j=2^(j-1)*2 by rw [←pow_succ,Nat.sub_add_cancel jp]]
    rw [show b.t*(2^(j-1)*2*r)=2*D.e by rw [er];ring]
    omega
  obtain ⟨ex,_,_⟩ := b.low od jp (w.level dd).le (low_pair D cd dd' zd) zd
  have eqn : 2^(i-j)*h = 2*k := by
    apply mul_left_cancel₀ (pow_ne_zero j (by decide : (2:ℤ)≠0))
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le ji,ek,eq,mul_assoc]
  rw [eqn,←eq,w.hd]
  rw [←eq] at zd
  apply w.aligned od cx cy ex _ zd _ (by omega) (by omega) e de
  · rw [←mul_assoc];exact en
  · rw [←mul_assoc];exact zh

end MSW.Place.ZCyclo
