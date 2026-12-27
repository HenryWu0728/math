module

public import MSW.ZCycloShape
public import MSW.ZRaw

/-!
Uniqueness of the lift for a fixed leading term. The two coordinate ratios
are principal units. If their odd powers differ from one, the two power-sum
equations force incompatible valuations.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo Lift Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y X Y u v z w U V : R} {m n d : ℤ} {s t : ℕ}

theorem even_four (om : Odd m) (ru : D.rd u=1) (hs : D.Lo (u^m-1) s)
    (d : ℤ) (et : 3*t=2*D.e) (st : t<s)
    (vu : D.Lo (V-U^2) t) :
    ∃ H, u^(4*d)-1=2*d*H ∧
      D.Lo (V*H - (2*V*(u^m-1)+3*(U*(u^m-1))^2)) (D.e+s+1) := by
  have ep := D.ep
  obtain ⟨l,diff⟩ := pow_close D ru om hs
  obtain ⟨w,hw⟩ := D.at_two.dvd ((l.pow 4).down (by omega))
  have lw := D.at_two.cancel (m:=D.e+s+1)
    (show D.Lo (2*w) (D.e+(D.e+s+1)) from hw ▸ (l.pow 4).down (by omega))
  let r := u-1
  let g := 2*r+3*r^2+2*r^3+w
  have eg : u^4=1+2*g := by unfold g r; linear_combination hw
  obtain ⟨b,hb⟩ := ZCyclo.normalize D g d
  let c := (d:R)-1+2*b
  refine ⟨g+g^2*c,by rw [show u^(4*d)=(u^4)^d from zp_nat_mul u 4 _,eg,hb]; unfold c; ring,?_⟩
  have e : D.Lo (g-(2*(u^m-1)+3*(u^m-1)^2)) (D.e+s+1) := by
    have a := D.at_two.lo.mul diff.reverse
    have b' := (square_err diff.reverse hs).left 3
    have c' := D.at_two.lo.mul (l.pow 3)
    unfold g r
    refine ((((a.down ?_).add (b'.down ?_)).add (c'.down ?_)).add lw).as_eq (by ring) <;> omega
  have lg : D.Lo g (min (D.e+s) (2*s)) := by
    have ll := (D.at_two.lo.mul hs).combine ((hs.pow 2).left 3)
      (c:=2*(u^m-1)+3*(u^m-1)^2) rfl (j:=min (D.e+s) (2*s)) (by omega) (by omega)
    simpa using (e.down (show min (D.e+s) (2*s) ≤ D.e+s+1 by omega)).add ll
  have h1 := ((lg.pow 2).right c).left V
  have h2 := (vu.mul (hs.pow 2)).left 3
  refine (((e.left V).add (h1.down ?_)).add (h2.down ?_)).as_eq (by ring) <;> omega

variable [CharZero R]
omit [CharP k 2] in
theorem field_twice (a : k) (m : ℤ) : a^(2*m)=(a^m)^2 := field_nmul a 2 m

omit [CharZero R] in
theorem cross (_hx : D.rd X ≠ 0) (hy : D.rd Y ≠ 0)
    (zm : ZS X Y m=0) (zn : ZS X Y n=0) (ne : D.rd X^n ≠ D.rd X^m)
    (l : D.Ex z s) (e : X^m*z+Y^m*w=0) : D.Ex (X^n*z+Y^n*w) s := by
  have a := D.zsum zm
  have b := D.zsum zn
  apply det l e (by rw [D.rd_zp]; exact zpow_ne_zero _ hy)
  simp only [map_sub,map_mul,D.rd_zp]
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
  rw [←D.lf_zp,←D.lf_zp] at pair
  have base := pair.sum
  have zm := g.zm
  unfold ZS at zm
  have neg : Y^m-D.lf (D.rd Y^m) = -(X^m-D.lf (D.rd X^m)) := by
    linear_combination zm-base
  have ex := g.et
  have ey := ex.neg.as_eq neg.symm
  have le := ex.lo
  have re := ey.lo
  have sl := l.lo.left (X^m)
  have sp := tp.trans st
  rcases g.kind with ⟨et,xn,d,od,ed⟩|⟨et,d,od,ed,xd⟩|⟨et,xn,dv,np⟩
  · have yn := show D.rd Y^n=D.rd Y^m by linear_combination D.zsum g.zn - D.zsum g.zm - xn
    have a := odd_step D om od ed hx g.cx xn le et tp st ru l.lo
    have b := odd_step D om od ed hy g.cy yn re et tp st rv r.lo
    dsimp only at a b
    rw [neg,show (-(X^m-D.lf (D.rd X^m)))^4=(X^m-D.lf (D.rd X^m))^4 by ring,
      show Y^m*(v^m-1) = -(X^m*(u^m-1)) from eq_neg_of_add_eq_zero_right em,
      show (-(X^m*(u^m-1)))^4=(X^m*(u^m-1))^4 by ring] at b
    have z := ((D.at_two.lo.mul (sl.pow 4))).down
      (show s+4*t+1 ≤ D.e+s*4 by omega)
    have h : D.Ex ((u^m-1)+(v^m-1)) s := by
      have nv : D.rd (Y^m) ≠ 0 := by rw [D.rd_zp]; exact zpow_ne_zero _ hy
      have cross : D.rd (Y^m*1-X^m*1) ≠ 0 := by
        have sep := pair.sep.symm
        rw [D.rd_lf,D.rd_lf] at sep
        simpa [sub_ne_zero,D.rd_zp] using sep
      simpa using det l em nv cross
    have lo : D.Lo (-((X^m-D.lf (D.rd X^m))^4*((u^m-1)+(v^m-1)))) (s+4*t+1) :=
      ((a.add b).add z).as_eq (by linear_combination en)
    have := ((ex.pow 4).mul h).neg.le lo
    omega
  · have yn : D.rd Y^d=D.rd Y^m := by
      have h := D.zsum g.zn
      rw [ed,field_twice,field_twice,← add_pow_char_of_commute (p:=2) (Commute.all _ _)] at h
      have eq : D.rd X^d+D.rd Y^d=1 := by
        have r' : (D.rd X^d+D.rd Y^d-1)^2=0 := by
          rw [sub_sq,h,show (2:k)=0 from CharTwo.two_eq_zero]
          simp [CharTwo.add_self_eq_zero]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero r')
      linear_combination eq - D.zsum g.zm - xd
    have nn : D.rd X^n ≠ D.rd X^m := by
      rw [ed,field_twice,xd]
      have sep := pair.sep
      rw [D.rd_lf,D.rd_lf] at sep
      have sq := congrArg D.rd pair.sq
      rw [map_pow,D.rd_lf,D.rd_lf] at sq
      exact sq.trans_ne sep.symm
    have aux (a : R) (ha : D.rd a ≠ 0) (ta : D.Lo (a^m-D.lf (D.rd a^m)) t)
        (da : D.rd a^d=D.rd a^m) : D.Lo (a^n-(a^m)^2) (2*t) := by
      have h := teich_pow D om ha ta d
      rw [da] at h
      rw [ed,twice]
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
    rw [←D.lf_zp,←D.lf_zp] at pair'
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
      apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne (Int.cast_ne_zero (α:=R).mpr nd))
      rw [← ed] at hL hM
      rw [hL,hM] at en
      linear_combination en
    exact ev_bad (cross hx hy g.zm g.zn xn l em) em h 3 zL zM sl sp

omit [CharZero R] in
theorem kill (ru : D.rd u=1) (om : Odd m) (h : u^m=1) : u=1 := by
  obtain ⟨a,e,ra⟩ := rd_linear ru om
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (u-1)*a=0 by linear_combination h-e)).resolve_right (principal ra).ne_zero

variable (D)
theorem lift_equal (p : Shape D x y m n t) (q : Shape D X Y m n t)
    (rx : D.rd x=D.rd X) (ry : D.rd y=D.rd Y)
    (close : D.Lo (x^m-X^m) (t+1)) : x=X ∧ y=Y := by
  have hx := nonzero q.cx
  have hy := nonzero q.cy
  obtain ⟨u,ru,ex⟩ := Lift.ratio D rx hx
  obtain ⟨v,rv,ey⟩ := Lift.ratio D ry hy
  have same (j : ℤ) (e : ZS x y j=0) (g : ZS X Y j=0) :
      X^j*(u^j-1)+Y^j*(v^j-1)=0 := by
    unfold ZS at e g
    rw [ex,ey,zp_mul,zp_mul] at e
    linear_combination e-g
  have em := same m p.zm q.zm
  have nx : D.rd (X^m) ≠ 0 := by rw [D.rd_zp]; exact zpow_ne_zero _ hx
  have ny : D.rd (Y^m) ≠ 0 := by rw [D.rd_zp]; exact zpow_ne_zero _ hy
  have z : u^m-1=0 := by
    by_contra nz
    obtain ⟨s,l⟩ := D.at_some nz
    have h := l.scale nx
    have r : D.Ex (v^m-1) s := by
      have e := h.neg.as_eq (show -(X^m*(u^m-1)) = Y^m*(v^m-1) by linear_combination -em)
      simpa using e.div (D.at_unit ny) rfl
    have st := h.le (close.as_eq (show x^m-X^m=X^m*(u^m-1) by rw [ex,zp_mul]; ring))
    exact separate q st ru rv l r em (same n p.zn q.zn)
  have w : v^m-1=0 := by
    rw [z,mul_zero,zero_add] at em
    exact (mul_eq_zero.mp em).resolve_left ((D.un _).mp ny).ne_zero
  rw [kill ru q.om (sub_eq_zero.mp z),mul_one] at ex
  rw [kill rv q.om (sub_eq_zero.mp w),mul_one] at ey
  exact ⟨ex,ey⟩

end MSW.Place.ZCyclo
