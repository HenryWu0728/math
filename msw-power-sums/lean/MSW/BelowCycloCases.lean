module

public import MSW.BelowCycloRaised

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2] [CharZero R] [PerfectRing k 2]
variable {x y : R} {j t m d i h n r l N : ℕ}
variable {b : Base D x y m} {w : Window b}

theorem odd_edge (b : Base D x y m) (cx : D.rd x^3=1) (cy : D.rd y^3=1)
    (on' : Odd n) (mn : m<n) (zn : 1+x^n+y^n=0)
    (jp : 0 < j) (od : Odd d) (zd : 1+x^(2^j*d)+y^(2^j*d)=0) :
    Aligned D x y m n b.t 1 := by
  have pp := cyclo_pair D cx cy zd
  have np : 0 < 2^j*d := Nat.mul_pos (Nat.pow_pos (by decide))
    (by rw [Nat.odd_iff] at od;omega)
  obtain ⟨w⟩ := window b (b.lowest np (dvd_mul_of_dvd_left (dvd_pow_self 2 jp.ne') _) pp zd)
  obtain ⟨s⟩ := second w on' mn (cyclo_pair D cx cy zn) zn
  have key : w.i=1 ∧ Odd s.r := by
    by_cases l : j ≤ w.i
    · exact s.low od jp (w.level l).le (low_pair D
        (by rw [pow_right_comm,cx,one_pow]) (by rw [pow_right_comm,cy,one_pow]) zd) zd
    obtain ⟨r,rp,er⟩ := w.factor (by omega : w.i<j) od
    rw [er] at pp zd
    obtain ⟨_,_,_,e,de⟩ := w.even rp pp zd
    exact s.high e de
  exact s.aligned key.1 key.2 cx cy zn

theorem not_both_low (b : Base D x y m) (cx : D.rd x^3=1) (cy : D.rd y^3=1)
    (jp : 0 < j) (od : Odd d) (oh : Odd h) (dh : d<h)
    (zd : 1+x^(2^j*d)+y^(2^j*d)=0) (zh : 1+x^(2^j*h)+y^(2^j*h)=0)
    (le : b.t*2^j < D.e) : False := by
  have cd : (D.rd x^(2^j*d))^3=1 := by rw [pow_right_comm,cx,one_pow]
  have dd : (D.rd y^(2^j*d))^3=1 := by rw [pow_right_comm,cy,one_pow]
  obtain ⟨r,oa,_,er⟩ := b.low_odd od jp le.le cd dd zd
  obtain ⟨ex,_,_⟩ := b.low od jp le.le (low_pair D cd dd zd) zd
  obtain ⟨_,et⟩ := b.raised od le.le ex
  rw [pow_mul x,pow_mul y] at zd zh
  have c : D.rd (x^(2^j))^3=1 := by rw [map_pow,pow_right_comm,cx,one_pow]
  have c' : D.rd (y^(2^j))^3=1 := by rw [map_pow,pow_right_comm,cy,one_pow]
  have ue := et.ne
  rw [map_pow D.lf] at ue
  obtain ⟨a⟩ := base_at D od (by rw [pow_right_comm,c,one_pow])
    (by rw [pow_right_comm,c',one_pow]) zd ue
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
    (rp : 0<r) (rl : r<l)
    (zr : 1+x^(2^w.i*2*r)+y^(2^w.i*2*r)=0) (zl : 1+x^(2^w.i*2*l)+y^(2^w.i*2*l)=0) :
    False := by
  obtain ⟨ar,br,_,_,de⟩ := w.even rp (cyclo_pair D cx cy zr) zr
  obtain ⟨al,bl,_,_,_⟩ := w.even (rp.trans rl) (cyclo_pair D cx cy zl) zl
  obtain ⟨⟨u,eu,lu,_⟩,⟨v,ev,lv,_⟩⟩ := w.units (h:=0) (by omega) (by omega)
  have cv {k : ℕ} (a : D.lf (D.rd x)^(2^w.i*2*k)=b.B^(2^w.i))
      (c : D.lf (D.rd y)^(2^w.i*2*k)=b.A^(2^w.i)) (z : 1+x^(2^w.i*2*k)+y^(2^w.i*2*k)=0) :
      1+b.B^(2^w.i)*(1+2*u)^k+b.A^(2^w.i)*(1+2*v)^k=0 := by
    rw [←eu,←ev,←pow_mul b.u,←pow_mul b.v,←a,←c,←mul_pow,←mul_pow,←b.ex,←b.ey]
    exact z
  have pos : 0<2*w.d-D.e := by have := w.dp;omega
  obtain ⟨k,kp,ku,kv⟩ := double_high (b.pair.pair_pow w.i).swap (lu.red pos) (lv.red pos)
    rp rl (cv ar br zr) (cv al bl zl)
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
  have np : 0 < 2^j*d := Nat.mul_pos (Nat.pow_pos (by decide))
    (by rw [Nat.odd_iff] at od;omega)
  obtain ⟨w⟩ := window b (b.lowest np (dvd_mul_of_dvd_left (dvd_pow_self 2 jp.ne') _) pp zd)
  have dd : j ≤ w.i := by
    by_contra! lt
    obtain ⟨r,rp,rd⟩ := w.factor lt od
    obtain ⟨l,lp,lh⟩ := w.factor (lt.trans_le ji) oh
    rw [rd] at zd dh
    rw [lh] at zh dh
    rcases lt_trichotomy r l with lt|eq|lt
    · exact not_both_high w cx cy nt rp lt zd zh
    · exact dh (by rw [eq])
    · exact not_both_high w cx cy nt lp lt zh zd
  have cd : (D.rd x^(2^j*d))^3=1 := by rw [pow_right_comm,cx,one_pow]
  have dd' : (D.rd y^(2^j*d))^3=1 := by rw [pow_right_comm,cy,one_pow]
  obtain ⟨r,ro,_,er⟩ := b.low_odd od jp (w.level dd).le cd dd' zd
  have hh : w.i < i := by
    by_contra! lt
    obtain ⟨l,lo,_,el⟩ := b.low_odd oh (jp.trans_le ji) (w.level lt).le
      (by rw [pow_right_comm,cx,one_pow]) (by rw [pow_right_comm,cy,one_pow]) zh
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
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) (n:=j))
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le ji,ek,eq,mul_assoc]
  rw [eqn,←eq,w.hd]
  rw [←eq] at zd
  apply w.aligned od cx cy ex _ zd _ (by omega) (by omega) e de
  · rw [←mul_assoc];exact en
  · rw [←mul_assoc];exact zh

end MSW.Place.Cyclo
