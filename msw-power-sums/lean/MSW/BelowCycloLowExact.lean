module

public import MSW.BelowCycloLowPower

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T A B r w : R} {j t m d h : ℕ}

omit [CharP k 2] in
theorem middle_lo (lr : D.Lo r t) (lw : D.Lo w t) (j : ℕ) :
    D.Lo ((r+w)^(2^j)-r^(2^j)-w^(2^j)) (D.e+t*2^j) := by
  obtain ⟨p,ep⟩ := lr
  obtain ⟨q,eq⟩ := lw
  obtain ⟨v,ev⟩ := middle p q j
  apply ((D.at_two.lo.mul ((show D.Lo (D.π^t) t from dvd_refl _).pow (2^j))).right v).as_eq
  rw [ep,eq,←mul_add,mul_pow,mul_pow,mul_pow,ev]
  ring

omit [CharP k 2] in
theorem corr_lo (D : Place R k) (A r : R) {j : ℕ} (pj : 0 < j) :
    D.Lo ((A+r)^(2^j)-A^(2^j)-r^(2^j)-2*(A*r)^(2^(j-1))) (D.e+D.e) := by
  obtain ⟨v,ev⟩ := two_terms A r pj
  exact ((D.at_two.lo.mul D.at_two.lo).right v).as_eq (by linear_combination -ev)

omit [CharP k 2] in
theorem exact_low (et : D.Ex T t) (tp : 0 < t) (pj : 0 < j)
    (le : t*2^j ≤ D.e) (pair : Pair D A B)
    (hr : D.Lo (r-T) (min (D.e+t) (2*t))) (hw : D.Lo (w-(-1)*T) (min (D.e+t) (2*t)))
    (z : 1+(A+r)^(2^j)+(B+w)^(2^j) = 0) :
    D.Ex ((r+w)^(2^j)) (D.e+t*2^(j-1)) := by
  let q := 2^(j-1)
  have fq : 2*q=2^j := by unfold q;rw [← pow_succ',Nat.sub_add_cancel pj]
  have hq : t*2^j = t*q+t*q := by rw [←fq,two_mul,mul_add]
  have qp : 0<t*q := Nat.mul_pos tp (Nat.pow_pos (by decide))
  have u : D.Lo (r-1*T) (min (D.e+t) (2*t)) := by rw [one_mul];exact hr
  have lr : D.Lo r t := hr.combine et.lo (by ring) (by omega) le_rfl
  have lw : D.Lo w t := hw.combine (et.lo.left (-1)) (by ring) (by omega) le_rfl
  have lq : t*2^(j-1) ≤ D.e := by change t*q ≤ D.e;omega
  have a := ((leading_pow et tp u lq).left (A^q))
  have b := ((leading_pow et tp hw lq).left (B^q))
  let C := A^q + B^q*(-1)^q
  have cn : D.rd C ≠ 0 := by
    have p := pair.pair_pow (j-1)
    unfold C q
    rw [map_add,map_mul,map_pow D.rd (-1),map_neg,map_one]
    intro e
    rcases Nat.even_or_odd (2^(j-1)) with j'|j'
    · rw [j'.neg_pow,one_pow,mul_one] at e
      have t' := congrArg D.rd p.sum
      rw [map_add,map_add,map_one,map_zero] at t'
      apply one_ne_zero (α:=k)
      linear_combination t' - e
    · rw [j'.neg_pow,one_pow] at e
      apply p.sep
      linear_combination e
  have pk := pair.pair_pow j
  have key : D.Ex (-(2*(C*T^q))) (D.e+t*q) := (D.at_two.mul ((et.pow q).scale cn)).neg
  apply key.transfer (m:=D.e+(t*q+1)) _ (by omega)
  have e := (corr_lo D A r pj).add (corr_lo D B w pj)
  have f := e.neg.combine (middle_lo lr lw j)
    (c:=(r+w)^(2^j)+2*((A*r)^q+(B*w)^q)) (j:=D.e+(t*q+1))
    (by unfold q;linear_combination -z+pk.sum) (by omega) (by omega)
  apply f.combine ((D.at_two.lo.mul (a.add b)).neg) _ le_rfl le_rfl
  unfold C q
  rw [one_pow]
  ring

variable (b : Base D x y m)

theorem Base.exact (od : Odd d) (pj : 0 < j) (le : b.t*2^j ≤ D.e)
    (ex : D.lf (D.rd x)^d = b.A) (ey : D.lf (D.rd y)^d = b.B)
    (z : 1+x^(2^j*d)+y^(2^j*d) = 0) :
    D.Ex ((1+x^d+y^d)^(2^j)) (D.e+b.t*2^(j-1)) := by
  have xx : x^d = b.A*b.u^d := by conv => lhs; rw [b.ex,mul_pow,ex]
  have yy : y^d = b.B*b.v^d := by conv => lhs; rw [b.ey,mul_pow,ey]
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
    rw [mul_comm (2^j),pow_mul,pow_mul] at z
    exact z
  exact (exact_low b.et b.tp pj le b.pair hr hw e).as_eq
    (by congr 1;unfold r w;linear_combination -b.pair.sum)

end MSW.Place.Cyclo
