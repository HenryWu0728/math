module

public import MSW.BelowCycloDeep

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2] [CharZero R]
variable {x y T A B : R} {j t m d i h n : ℕ}
variable {b : Base D x y m} (w : Window b)

omit [CharZero R] in
theorem Base.pair_odd (b : Base D x y m) (od : Odd d)
    (pair : Pair D (D.lf (D.rd x)^d) (D.lf (D.rd y)^d))
    (z : 1+x^d+y^d=0) :
    D.lf (D.rd x)^d=b.A ∧ D.lf (D.rd y)^d=b.B := by
  rcases b.pair.compare pair with eq|⟨ex,ey⟩
  · exact eq
  have xx : x^d=b.B*b.u^d := by conv => lhs; rw [b.ex,mul_pow,ex]
  have yy : y^d=b.A*b.v^d := by conv => lhs; rw [b.ey,mul_pow,ey]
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
    (g : d = m+2^i*h) (pair : Pair D (D.lf (D.rd x)^d) (D.lf (D.rd y)^d))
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
    rw [←e,map_pow,D.rd_lf] at na
    intro h;rw [h,zero_pow (by have := Nat.odd_iff.mp b.om; omega)] at na; exact na rfl
  have hy : D.rd y ≠ 0 := by
    have e := b.b
    have nb := b.pair.nb
    rw [←e,map_pow,D.rd_lf] at nb
    intro h;rw [h,zero_pow (by have := Nat.odd_iff.mp b.om; omega)] at nb; exact nb rfl
  have eqx : x = D.lf (D.rd x)*(1+(b.u-1)) := by rw [add_sub_cancel];exact b.ex
  have eqy : y = D.lf (D.rd y)*(1+(b.u-1)*l) := by rw [←el,add_sub_cancel];exact b.ey
  by_contra! le
  apply Below.bound D b.om ip oh hx hy (hu.lo.red b.tp) eqx eqy
  · have e := congrArg D.rd (ex.trans b.a.symm)
    rw [map_pow,map_pow,D.rd_lf,g,pow_add] at e
    apply mul_left_cancel₀ (pow_ne_zero m hx)
    rw [mul_one,e]
  · have e := congrArg D.rd (ey.trans b.b.symm)
    rw [map_pow,map_pow,D.rd_lf,g,pow_add] at e
    apply mul_left_cancel₀ (pow_ne_zero m hy)
    rw [mul_one,e]
  · rw [b.tx,b.ty];linear_combination b.pair.sum
  · rw [←g];exact z
  · exact (hu.pow _).dvd (D.at_two.lo.down
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)).trans (w.hd.le.trans w.de.le)))

theorem Window.even (np : 0<n)
    (pq : Pair D (D.lf (D.rd x)^(2^w.i*2*n)) (D.lf (D.rd y)^(2^w.i*2*n)))
    (z : 1+x^(2^w.i*2*n)+y^(2^w.i*2*n)=0) :
    D.lf (D.rd x)^(2^w.i*2*n)=b.B^(2^w.i) ∧ D.lf (D.rd y)^(2^w.i*2*n)=b.A^(2^w.i) ∧
      2 ∣ n ∧ D.Lo (b.T^(2^w.i)+w.s^2) D.e ∧ 3*w.d=2*D.e := by
  have ze : 1+(D.lf (D.rd x)^(2^w.i*2*n)+0)*b.u^(2^w.i*2*n)+
      (D.lf (D.rd y)^(2^w.i*2*n)-0)*b.v^(2^w.i*2*n)=0 := by
    rw [add_zero,sub_zero,←mul_pow,←mul_pow,←b.ex,←b.ey]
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

end MSW.Place.Cyclo
