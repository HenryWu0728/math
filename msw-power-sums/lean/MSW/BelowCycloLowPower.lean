module

public import MSW.BelowCycloHighPower

@[expose] public section

/-! Low even indices. Raising an odd deformation to a power of two leaves
one correction, of depth e plus half the depth of the leading term. -/
noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T A B P Q r w : R} {j t m d h n : ℕ}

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
    rw [pow_right_comm,←pow_mul _ d,mul_comm d,one_pow]
    exact cx
  have cb : b^3=1 := by
    apply inj
    unfold b
    rw [pow_right_comm,←pow_mul _ d,mul_comm d,one_pow]
    exact cy
  have e : 1+a+b=0 := by
    apply inj
    unfold a b
    rw [add_pow_expChar_pow,add_pow_expChar_pow,←pow_mul,←pow_mul,mul_comm d,one_pow,
      zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))]
    exact Below.reduce D z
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
  rw [←map_pow D.lf,←map_pow D.lf]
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

variable (b : Base D x y m)

theorem Base.leading (od : Odd d) :
    D.Lo (b.u^d-1-b.B*b.T) (min (D.e+b.t) (2*b.t)) ∧
    D.Lo (b.v^d-1-(-b.A)*b.T) (min (D.e+b.t) (2*b.t)) := by
  have eu : b.u^m-1=b.B*b.T := by rw [b.xu];ring
  have ev : b.v^m-1=(-b.A)*b.T := by rw [b.yv];ring
  rw [←eu,←ev]
  exact ⟨principal_pow D b.ru b.om ((b.et.lo.left _).as_eq eu.symm) od,
    principal_pow D b.rv b.om ((b.et.lo.left _).as_eq ev.symm) od⟩

omit [CharP k 2] in
theorem leading_pow (et : D.Ex T t) (tp : 0<t) (hr : D.Lo (r-A*T) (min (D.e+t) (2*t)))
    (le : t*(2^j) ≤ D.e) :
    D.Lo (r^(2^j)-A^(2^j)*T^(2^j)) (t*2^j+1) := by
  induction j with
  | zero =>
    simp only [pow_zero,pow_one,mul_one]
    exact hr.down (by have := D.ep; omega)
  | succ j ih =>
    rw [pow_succ 2 j, pow_mul, pow_mul, pow_mul,←mul_pow,←mul_assoc] at *
    have h := ih (by omega)
    let u := t*2^j
    have l : D.Lo (A^(2^j)*T^(2^j)) u := (et.lo.pow _).left _
    exact ((h.pow 2).combine ((D.at_two.lo.mul h).mul l)
      (by ring) (by omega) (by unfold u;omega))

omit [CharP k 2] in
theorem leading_even (et : D.Ex T t) (tp : 0<t) (hr : D.Lo (r-A*T) (min (D.e+t) (2*t)))
    (pj : 0 < j) (le : t*2^j ≤ D.e) :
    D.Lo ((1+r)^(2^j)-1-A^(2^j)*T^(2^j)) (t*2^j+1) := by
  obtain ⟨s,hs⟩ := two_terms 1 r pj
  rw [one_pow,one_mul] at hs
  have v : D.Lo r t := hr.combine (et.lo.left A) (by ring) (by omega) le_rfl
  have l : D.Lo ((1+r)^(2^j)-1-r^(2^j)) (t*2^j+1) := by
    have hp : 0 < t*2^(j-1) := Nat.mul_pos tp (Nat.pow_pos (by decide))
    exact (D.at_two.lo.mul (v.pow (2^(j-1)))).combine
      ((D.at_two.lo.mul D.at_two.lo).right s) (by linear_combination -hs)
      (by omega) (by have := D.ep;omega)
  exact l.sclose (leading_pow et tp hr le) le_rfl le_rfl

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
  have xx : x^d = b.B*b.u^d := by conv => lhs; rw [b.ex,mul_pow,ex]
  have yy : y^d = b.A*b.v^d := by conv => lhs; rw [b.ey,mul_pow,ey]
  rw [mul_comm (2^j),pow_mul,pow_mul,xx,yy,mul_pow,mul_pow] at z
  have key : D.Lo (b.T^(2^j)) (b.t*2^j+1) := by
    apply (u.left (b.B^(2^j))).combine (v.left (b.A^(2^j))) _ le_rfl le_rfl
    linear_combination z - p.sum - b.T^(2^j)*(p.sq+p.sq'+p.sum)
  have := (b.et.pow _).le key
  omega

end MSW.Place.Cyclo
