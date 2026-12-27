module

public import MSW.ZCycloHigh
public import MSW.ZCycloShape
public import MSW.ZBelow

/-!
For two odd degrees the gap lies above the index in `Window`. The leading
congruence for this gap gives two possible relations among the valuations.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2] [CharZero R]
variable {x y T A B : R} {j t i h : ℕ} {m d n : ℤ}
variable {b : Base D x y m} (w : Window b)

omit [CharZero R] in
theorem Base.pair_odd (b : Base D x y m) (od : Odd d)
    (pair : Pair D (D.lf (D.rd x)^d) (D.lf (D.rd y)^d))
    (z : 1+x^d+y^d=0) :
    D.lf (D.rd x)^d=b.A ∧ D.lf (D.rd y)^d=b.B := by
  rcases b.pair.compare pair with eq|⟨ex,ey⟩
  · exact eq
  have xx : x^d=b.B*b.u^d := by conv => lhs; rw [b.ex,zp_mul,ex]
  have yy : y^d=b.A*b.v^d := by conv => lhs; rw [b.ey,zp_mul,ey]
  obtain ⟨a,c⟩ := b.leading od
  rw [xx,yy] at z
  have tp := b.tp
  have ep := D.ep
  have l : D.Lo ((b.B-b.A)*b.T) (b.t+1) := by
    apply (a.left b.B).combine (c.left b.A) _ (by omega) (by omega)
    linear_combination z-b.pair.sum - b.T*(b.pair.sq'-b.pair.sq)
  have e := b.et.scale (show D.rd (b.B-b.A)≠0 by rw [map_sub];exact sub_ne_zero.mpr b.pair.sep.symm)
  have := e.le l
  omega

omit [CharZero R] in
theorem Window.gap_high [PerfectRing k 2] (od : Odd d) (ip : 0 < i) (oh : Odd h)
    (g : d = m+((2^i*h:ℕ):ℤ)) (pair : Pair D (D.lf (D.rd x)^d) (D.lf (D.rd y)^d))
    (z : 1+x^d+y^d=0) : w.i < i := by
  obtain ⟨ex,ey⟩ := b.pair_odd od pair z
  have hu : D.Ex (b.u-1) b.t := by
    have eu : b.u^m-1=b.B*b.T := by rw [b.xu];ring
    have ue := (b.et.scale b.pair.nb).as_eq eu.symm
    exact ue.transfer (pow_close D b.ru b.om ue.lo).2.reverse (by have := D.ep;have := b.tp;omega)
  have hv : D.Lo (b.v-1) b.t :=
    (pow_close D b.rv b.om ((b.et.lo.left (-b.A)).as_eq
      (by rw [b.yv];ring))).1
  obtain ⟨l,el⟩ := hu.dvd hv
  have hx : D.rd x ≠ 0 := by
    have e := b.a
    have na := b.pair.na
    rw [←e,D.rd_zp,D.rd_lf] at na
    intro h;rw [h,zero_zpow _ (odd_ne b.om)] at na; exact na rfl
  have hy : D.rd y ≠ 0 := by
    have e := b.b
    have nb := b.pair.nb
    rw [←e,D.rd_zp,D.rd_lf] at nb
    intro h;rw [h,zero_zpow _ (odd_ne b.om)] at nb; exact nb rfl
  have eqx : x = D.lf (D.rd x)*(1+(b.u-1)) := by rw [add_sub_cancel];exact b.ex
  have eqy : y = D.lf (D.rd y)*(1+(b.u-1)*l) := by rw [←el,add_sub_cancel];exact b.ey
  by_contra! le
  apply Below.zbound D b.om ip oh hx hy (hu.lo.red b.tp) eqx eqy
  · have e := congrArg D.rd (ex.trans b.a.symm)
    rw [D.rd_zp,D.rd_zp,D.rd_lf,g,zpow_add₀ hx,zpow_natCast] at e
    apply mul_left_cancel₀ (zpow_ne_zero m hx)
    rw [mul_one,e]
  · have e := congrArg D.rd (ey.trans b.b.symm)
    rw [D.rd_zp,D.rd_zp,D.rd_lf,g,zpow_add₀ hy,zpow_natCast] at e
    apply mul_left_cancel₀ (zpow_ne_zero m hy)
    rw [mul_one,e]
  · rw [b.tx,b.ty];linear_combination b.pair.sum
  · rw [←g];exact z
  · exact (hu.pow _).dvd (D.at_two.lo.down
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)).trans (w.hd.le.trans w.de.le)))

theorem Window.even (np : n≠0)
    (pq : Pair D (D.lf (D.rd x)^(2^w.i*2*n)) (D.lf (D.rd y)^(2^w.i*2*n)))
    (z : 1+x^(2^w.i*2*n)+y^(2^w.i*2*n)=0) :
    D.lf (D.rd x)^(2^w.i*2*n)=b.B^(2^w.i) ∧ D.lf (D.rd y)^(2^w.i*2*n)=b.A^(2^w.i) ∧
      2 ∣ n ∧ D.Lo (b.T^(2^w.i)+w.s^2) D.e ∧ 3*w.d=2*D.e := by
  have ze : 1+(D.lf (D.rd x)^(2^w.i*2*n)+0)*b.u^(2^w.i*2*n)+
      (D.lf (D.rd y)^(2^w.i*2*n)-0)*b.v^(2^w.i*2*n)=0 := by
    rw [add_zero,sub_zero,←zp_mul,←zp_mul,←b.ex,←b.ey]
    exact z
  obtain ⟨pa,qb,e⟩ := w.high (h:=0) (by omega) (by omega) pq (map_zero _) np ze
  simp only [add_zero,zero_mul,one_mul] at e
  have de := w.de
  have ed := w.ed
  unfold digit at e
  split at e
  · rw [zero_mul,add_zero] at e
    exact (de.not_ge (w.tq.le e)).elim
  rw [one_mul] at e
  have := w.tq.tie (w.ls.pow 2) e de
  exact ⟨pa,qb,by omega,e,by omega⟩

structure Second (n : ℤ) where
  r : ℕ
  rp : 0 < r
  nr : n=m+((2^w.i*2*r:ℕ):ℤ)
  ip : 0 < w.i
  ra : b.B^(2^w.i)=b.A
  rb : b.A^(2^w.i)=b.B
  ex : D.lf (D.rd x)^n=b.A
  ey : D.lf (D.rd y)^n=b.B
  main : ∀ h : ℕ, 2*h≤w.d → h≤2*w.d-D.e →
    D.Lo ((1+b.T)*(b.T^(2^w.i)+Cyclo.digit R r*w.s^2)+b.T*w.s) (D.e+h)

theorem second [PerfectRing k 2] (on' : Odd n) (mn : m<n)
    (pq : Pair D (D.lf (D.rd x)^n) (D.lf (D.rd y)^n)) (z : 1+x^n+y^n=0) :
    Nonempty (Second w n) := by
  obtain ⟨ex,ey⟩ := b.pair_odd on' pq z
  obtain ⟨i,h,ip,oh,g⟩ := gap b.om on' mn.ne
  have gn : n=m+((2^i*h:ℕ):ℤ) := g.resolve_right (by omega)
  have gt := w.gap_high on' ip oh gn pq z
  obtain ⟨r,gr⟩ := (pow_dvd_pow (2:ℕ) (show w.i+1 ≤ i by omega)).trans (dvd_mul_right (2^i) h)
  rw [pow_succ] at gr
  rw [gr] at gn
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at gn;omega)
  have ze : 1+(b.A+b.T)*b.u^(2^w.i*2*r)+(b.B-b.T)*b.v^(2^w.i*2*r)=0 := by
    have xx : x^n = b.A*b.u^n := by conv => lhs;rw [b.ex,zp_mul,ex]
    have yy : y^n = b.B*b.v^n := by conv => lhs;rw [b.ey,zp_mul,ey]
    rw [xx,yy,gn,zp_add (principal b.ru),zp_add (principal b.rv),zp_nat,zp_nat,b.xu,b.yv] at z
    linear_combination z + b.T*(b.v^(2^w.i*2*r)-b.u^(2^w.i*2*r))*b.pair.prod
  have rt := b.et.lo.red b.tp
  have zz : 1+(b.A+b.T)*b.u^((2:ℤ)^w.i*2*r)+(b.B-b.T)*b.v^((2:ℤ)^w.i*2*r)=0 := by
    simpa [highmul,zp_nat,pow_mul] using ze
  obtain ⟨a,c,_⟩ := w.high (h:=0) (by omega) (by omega) b.pair rt (by omega : (r:ℤ)≠0) zz
  have ii : 0 < w.i := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,pow_zero,pow_one] at a
    exact b.pair.sep (congrArg D.rd a)
  refine ⟨⟨r,rp,gn,ii,a.symm,c.symm,ex,ey,fun h hh fh => ?_⟩⟩
  have dr : digit R (r:ℤ)=Cyclo.digit R r := by
    unfold digit Cyclo.digit
    split_ifs <;> first | rfl | omega
  rw [←dr]
  exact (w.high hh fh b.pair rt (by omega : (r:ℤ)≠0) zz).2.2

variable {w}

omit [CharP k 2] [CharZero R] in
theorem Second.twice (s : Second w n) : 2*b.t ≤ w.d := by
  rw [←w.hd,mul_comm 2]
  exact Nat.mul_le_mul_left _ (Below.succPow s.ip)

omit [CharP k 2] [CharZero R] in
theorem Second.slopes (s : Second w n) :
    (D.e=w.d+b.t ∧ (Odd s.r ∨ 4*b.t ≤ w.d)) ∨
    (D.e+b.t=2*w.d ∧ 2 ∣ s.r) := by
  have e := s.main 0 (by omega) (by omega)
  rw [add_zero] at e
  have de := w.de
  have ed := w.ed
  have tp := b.tp
  have twice := s.twice
  have un : D.rd (1+b.T) ≠ 0 := by simp [b.et.lo.red tp]
  unfold Cyclo.digit at e
  split at e
  · rename_i odd
    rw [zero_mul,add_zero] at e
    have he := (w.tq.scale un).tie (b.et.mul w.ls) e de
    exact Or.inl ⟨by omega, Or.inl (Nat.odd_iff.mpr odd)⟩
  · rename_i even
    rw [one_mul,mul_add] at e
    have he := triple (w.tq.scale un) ((w.ls.pow 2).scale un) (b.et.mul w.ls) e de
    have r : 2 ∣ s.r := by omega
    rcases he with he|he|he
    · exact Or.inr ⟨by omega,r⟩
    · by_cases ii : w.i=1
      · have hd := w.hd
        rw [ii,pow_one] at hd
        exact Or.inr ⟨by omega,r⟩
      have hi := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤w.i by have := s.ip;omega)
      have ht : 4*b.t ≤ w.d := by
        rw [←w.hd,mul_comm 4]
        exact Nat.mul_le_mul_left _ hi
      exact Or.inl ⟨by omega,Or.inr ht⟩
    · exact Or.inr ⟨by omega,r⟩

omit [CharP k 2] [CharZero R] in
theorem Second.depth_odd (s : Second w n) : ∃ a : ℕ, Odd a ∧ D.e=b.t*a := by
  have hi := even_iff_two_dvd.mpr (dvd_pow_self 2 s.ip.ne')
  rw [Nat.even_iff] at hi
  rcases s.slopes with ⟨e,_⟩|⟨e,_⟩
  · exact ⟨2^w.i+1,Nat.odd_iff.mpr (by omega),by rw [e,←w.hd,mul_add,mul_one]⟩
  · exact ⟨2*2^w.i-1,Nat.odd_iff.mpr (by have := Below.succPow s.ip;omega),
      by rw [Nat.mul_sub,mul_one,mul_left_comm,w.hd];omega⟩

end MSW.Place.ZCyclo
