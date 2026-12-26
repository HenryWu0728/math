module

public import MSW.LiftOdd

@[expose] public section
noncomputable section
namespace MSW.Place.Lift
open Cyclo Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2] [CharZero R]
variable {x y X Y u v U V P Q z w : R} {m n d s t : ℕ}

omit [CharZero R] [CharP k 2] in
theorem det (l : D.Ex z s) (e : U*z+V*w=0) (nv : D.rd V ≠ 0)
    (ne : D.rd (V*P-U*Q) ≠ 0) : D.Ex (P*z+Q*w) s := by
  have h := (l.scale ne).as_eq (show (V*P-U*Q)*z=V*(P*z+Q*w) by linear_combination -Q*e)
  simpa using h.div (D.at_unit nv) rfl

omit [CharZero R] [CharP k 2] in
theorem ev_bad (h : D.Ex (P*z+Q*w) s) (e : U*z+V*w=0)
    {L M : R} (g : L+M=0) (c : R)
    (hl : D.Lo (L-(2*P*z+c*(U*z)^2)) (D.e+s+1))
    (hm : D.Lo (M-(2*Q*w+c*(V*w)^2)) (D.e+s+1)) (sl : D.Lo (U*z) s)
    (sp : 0<s) : False := by
  have u := ((D.at_two.lo.mul (sl.pow 2)).left c).down (show D.e+s+1≤D.e+s*2 by omega)
  have z' : D.Lo (-(2*(P*z+Q*w))) (D.e+s+1) := by
    apply ((hl.add hm).add u).as_eq
    linear_combination g + c*(U*z-V*w)*e
  exact Nat.not_succ_le_self _ ((D.at_two.mul h).neg.le z')

omit [CharZero R] in
theorem cross (_hx : D.rd X ≠ 0) (hy : D.rd Y ≠ 0)
    (zm : S X Y m=0) (zn : S X Y n=0) (ne : D.rd X^n ≠ D.rd X^m)
    (l : D.Ex z s) (e : X^m*z+Y^m*w=0) : D.Ex (X^n*z+Y^n*w) s := by
  have a := D.odd_sum zm
  have b := D.odd_sum zn
  apply det l e (by rw [map_pow]; exact pow_ne_zero _ hy)
  simp only [map_sub,map_mul,map_pow]
  intro eq
  apply ne
  linear_combination eq - D.rd X^n*a + D.rd X^m*b

theorem separate (g : Shape D X Y m n t) (st : t<s)
    (ru : D.rd u=1) (rv : D.rd v=1)
    (l : D.Ex (u^m-1) s) (r : D.Ex (v^m-1) s)
    (em : X^m*(u^m-1)+Y^m*(v^m-1)=0)
    (en : X^n*(u^n-1)+Y^n*(v^n-1)=0) : False := by
  have om := g.om
  have tp := g.tp
  have hx := nonzero g.cx
  have hy := nonzero g.cy
  have pair := cyclo_pair D g.cx g.cy (m:=m) g.zm
  rw [← map_pow D.lf,← map_pow D.lf] at pair
  have base := pair.sum
  have zm := g.zm
  unfold S at zm
  have neg : Y^m-D.lf (D.rd Y^m) = -(X^m-D.lf (D.rd X^m)) := by
    linear_combination zm-base
  have ex := g.et
  have ey := ex.neg.as_eq neg.symm
  have le := ex.lo
  have re := ey.lo
  have sl := l.lo.left (X^m)
  have sp := tp.trans st
  rcases g.kind with ⟨et,xn,d,od,ed⟩|⟨et,d,od,ed,xd⟩|⟨et,xn,dv,np⟩
  · have yn := partner D (x:=X) (y:=Y) (a:=n) (b:=m) g.zn g.zm xn
    have a := odd_step D om od ed hx g.cx xn le et tp st ru l.lo
    have b := odd_step D om od ed hy g.cy yn re et tp st rv r.lo
    dsimp only at a b
    rw [neg,show (-(X^m-D.lf (D.rd X^m)))^4=(X^m-D.lf (D.rd X^m))^4 by ring,
      show Y^m*(v^m-1) = -(X^m*(u^m-1)) from eq_neg_of_add_eq_zero_right em,
      show (-(X^m*(u^m-1)))^4=(X^m*(u^m-1))^4 by ring] at b
    have z := ((D.at_two.lo.mul (sl.pow 4))).down
      (show s+4*t+1 ≤ D.e+s*4 by omega)
    have h : D.Ex ((u^m-1)+(v^m-1)) s := by
      have nv : D.rd (Y^m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hy
      have cross : D.rd (Y^m*1-X^m*1) ≠ 0 := by
        have sep := pair.sep.symm
        rw [D.rd_lf,D.rd_lf] at sep
        simpa [sub_ne_zero] using sep
      simpa using det l em nv cross
    have lo : D.Lo (-((X^m-D.lf (D.rd X^m))^4*((u^m-1)+(v^m-1)))) (s+4*t+1) :=
      ((a.add b).add z).as_eq (by linear_combination en)
    have := ((ex.pow 4).mul h).neg.le lo
    omega
  · have yn : D.rd Y^d=D.rd Y^m := by
      have h := D.odd_sum g.zn
      rw [ed,Nat.mul_comm,pow_mul,pow_mul,← add_pow_char_of_commute (p:=2) (Commute.all _ _)] at h
      have eq : D.rd X^d+D.rd Y^d=1 := by
        have r' : (D.rd X^d+D.rd Y^d-1)^2=0 := by
          rw [sub_sq,h,show (2:k)=0 from CharTwo.two_eq_zero]
          simp [CharTwo.add_self_eq_zero]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero r')
      linear_combination eq - D.odd_sum g.zm - xd
    have nn : D.rd X^n ≠ D.rd X^m := by
      rw [ed,Nat.mul_comm,pow_mul,xd]
      have sep := pair.sep
      rw [D.rd_lf,D.rd_lf] at sep
      have sq := congrArg D.rd pair.sq
      rw [map_pow,D.rd_lf,D.rd_lf] at sq
      exact sq.trans_ne sep.symm
    have aux (a : R) (ha : D.rd a ≠ 0) (ta : D.Lo (a^m-D.lf (D.rd a^m)) t)
        (da : D.rd a^d=D.rd a^m) : D.Lo (a^n-(a^m)^2) (2*t) := by
      have h := teich_pow D om ha ta d
      rw [da] at h
      rw [ed,Nat.mul_comm,pow_mul]
      have l' : D.Lo (a^d-a^m) t := h.sclose ta.reverse le_rfl le_rfl
      have j := l'.mul (l'.add (D.at_two.lo.down (show t≤D.e by omega) |>.right (a^m)))
      rw [two_mul]
      exact j.as_eq (by ring)
    have k' := cross hx hy g.zm g.zn nn l em
    subst n
    apply ev_bad k' em en 1 _ _ sl sp
    · rw [one_mul]; exact even_two om ru l.lo od et st (aux X hx le xd)
    · rw [one_mul]; exact even_two om rv r.lo od et st (aux Y hy re yn)
  · have pair' := cyclo_pair D g.cx g.cy (m:=n) g.zn
    rw [← map_pow D.lf,← map_pow D.lf] at pair'
    have sw := (pair.compare pair').resolve_left (fun h ↦ xn (by
      simpa using congrArg D.rd h.1))
    have x2 : D.Lo (X^n-(X^m)^2) t := by
      have h := teich_pow D om hx le n
      apply D.same.mp
      rw [h.eq,sw.1,← pair.sq,map_pow (D.tr _) (X^m) 2,le.eq,map_pow]
    have y2 : D.Lo (Y^n-(Y^m)^2) t := by
      have h := teich_pow D om hy re n
      apply D.same.mp
      rw [h.eq,sw.2,← pair.sq',map_pow (D.tr _) (Y^m) 2,re.eq,map_pow]
    obtain ⟨d,ed⟩ := dv
    obtain ⟨L,hL,zL⟩ := even_four om ru l.lo d et st x2
    obtain ⟨M,hM,zM⟩ := even_four om rv r.lo d et st y2
    have h : X^n*L+Y^n*M=0 := by
      have nd : d ≠ 0 := by omega
      apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne (Nat.cast_ne_zero (R:=R).mpr nd))
      rw [← ed] at hL hM
      rw [hL,hM] at en
      linear_combination en
    exact ev_bad (cross hx hy g.zm g.zn xn l em) em h 3 zL zM sl sp

end MSW.Place.Lift
