module

public import MSW.ZCycloGap

/-!
With two odd degrees, the remaining even degree forces the index in
`Window` to equal one. The resulting cubic congruence gives `Second.aligned`.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T A B P Q u v X Y : R} {j t i h r l N : ℕ} {m d n : ℤ}
variable {b : Base D x y m} {w : Window b}

theorem deformation (om : Odd m) (oh : Odd h) (ru : D.rd u=1)
    (ll : D.Lo T l) (nl : N ≤ 2*l) (el : N ≤ D.e+l)
    (uw : D.Lo (u^m-1-T) N) (hn : l ≤ N)
    (eq : Y=X*u^h ∨ X=Y*u^h) :
    D.Lo (Y-X-X*T) N := by
  have ml : D.Lo (u^m-1) l := uw.combine ll (by ring) hn le_rfl
  have ww := (principal_pow D ru om ml (show Odd (h:ℤ) by exact_mod_cast oh)).sclose uw (by omega : N≤_) le_rfl
  rw [zp_nat] at ww
  have ul : D.Lo (u^h-1) l := ww.combine ll (by ring) hn le_rfl
  rcases eq with eq|eq
  · exact (ww.left X).as_eq (by rw [eq];ring)
  have g : D.Lo (Y-X-X*(u^h-1)) N :=
    ((ul.pow 2).right Y).neg.combine ((D.at_two.lo.mul ul).right Y).neg
      (by rw [eq];ring) (by omega) el
  exact g.combine (ww.left X) (by ring) le_rfl le_rfl

omit [CharP k 2] in
theorem low_eq {v : R} (rv : D.rd v=1) (g : Gap m d i h) (ex : x^m=A*v^m) (ey : x^d=A*v^d) :
    x^(2*d)=x^(2*m)*(v^(2^i*2))^h ∨ x^(2*m)=x^(2*d)*(v^(2^i*2))^h := by
  rw [twice x d,ZCyclo.twice x m,ex,ey,←pow_mul v]
  rcases g with g|g
  · left
    rw [g,zp_add (principal rv),zp_nat,show 2^i*2*h=(2^i*h)*2 by ring,pow_mul v (2^i*h)]
    ring
  · right
    rw [g,zp_add (principal rv),zp_nat,show 2^i*2*h=(2^i*h)*2 by ring,pow_mul v (2^i*h)]
    ring

theorem high_change (oh : Odd h) (ru : D.rd u=1)
    (uu : D.Lo (u-1-2*T) (D.e+D.e))
    (eq : Y=X*u^h ∨ X=Y*u^h) :
    D.Lo (Y-X-2*X*T) (D.e+D.e) := by
  have j : D.Lo (u^(1:ℤ)-1-2*T) (D.e+D.e) := by rw [show u^(1:ℤ)=u by simpa using zp_nat u 1];exact uu
  exact (deformation (show Odd (1:ℤ) by decide) oh ru (D.at_two.lo.right T)
    (by omega : D.e+D.e≤2*D.e) le_rfl j (by omega) eq).as_eq (by ring)

omit [CharP k 2] in
theorem Base.coordinates (b : Base D x y m) (ex : D.lf (D.rd x)^d=b.A)
    (ey : D.lf (D.rd y)^d=b.B) :
    x^m=b.A*b.u^m ∧ y^m=b.B*b.v^m ∧ x^d=b.A*b.u^d ∧ y^d=b.B*b.v^d := by
  refine ⟨?_,?_,?_,?_⟩
  · conv => lhs;rw [b.ex,zp_mul,b.a]
  · conv => lhs;rw [b.ey,zp_mul,b.b]
  · conv => lhs;rw [b.ex,zp_mul,ex]
  · conv => lhs;rw [b.ey,zp_mul,ey]

theorem Second.low_high (s : Second w n) (oh : Odd h) (g : Gap m d w.i h)
    (ex : D.lf (D.rd x)^d=b.A) (ey : D.lf (D.rd y)^d=b.B)
    (z : 1+x^(2*d)+y^(2*d)=0) :
    D.Lo (b.T+b.T^2+w.s*(1+b.T^2)+b.T^(2^w.i)*b.T^2) D.e := by
  obtain ⟨xm,ym,xd,yd⟩ := b.coordinates ex ey
  obtain ⟨⟨u,eu,_,wu⟩,⟨v,ev,_,wv⟩⟩ := w.units (h:=0) (by omega) (by omega)
  rw [add_zero,s.ra,s.rb] at wu wv
  have ux := high_change oh (show D.rd (b.u^(2^w.i*2))=1 by simp [b.ru])
    (show D.Lo (b.u^(2^w.i*2)-1-2*u) (D.e+D.e) by
      rw [show b.u^(2^w.i*2)-1-2*u=0 by linear_combination eu]; exact D.lzero _) (low_eq b.ru g xm xd)
  have vy := high_change oh (show D.rd (b.v^(2^w.i*2))=1 by simp [b.rv])
    (show D.Lo (b.v^(2^w.i*2)-1-2*v) (D.e+D.e) by
      rw [show b.v^(2^w.i*2)-1-2*v=0 by linear_combination ev]; exact D.lzero _) (low_eq b.rv g ym yd)
  let K := (b.A-b.B)*b.T+b.T^2
  have base : 1+x^(2*m)+y^(2*m)=2*K := by
    rw [ZCyclo.twice,ZCyclo.twice,b.tx,b.ty]
    unfold K
    linear_combination (b.A+b.B-1)*b.pair.sum-2*b.pair.prod
  have ke : D.Lo (K+x^(2*m)*u+y^(2*m)*v) D.e := by
    apply D.at_two.cancel
    exact ((ux.add vy).neg).as_eq (by linear_combination base-z)
  apply D.vanish.mp
  have e := ke.vanish
  rw [ZCyclo.twice,ZCyclo.twice,b.tx,b.ty,map_add,map_add,map_mul,map_mul,wu.eq,wv.eq] at e
  unfold K at e
  have a := congrArg (D.tr D.e) b.pair.sq
  have b' := congrArg (D.tr D.e) b.pair.sq'
  have p := congrArg (D.tr D.e) b.pair.prod
  have sm := congrArg (D.tr D.e) b.pair.sum
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero] at e a b' p sm ⊢
  grind

theorem Second.no_long (s : Second w n) (oh : Odd h) (g : Gap m d w.i h)
    (ex : D.lf (D.rd x)^d=b.A) (ey : D.lf (D.rd y)^d=b.B)
    (z : 1+x^(2*d)+y^(2*d)=0) (ev : 2 ∣ s.r) : False := by
  have f := (s.low_high oh g ex ey z).vanish
  have e := (s.main 0 (by omega) (by omega)).vanish
  rw [add_zero,Cyclo.digit,ite_eq_right (by omega),one_mul] at e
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
  rw [←zp_comm, um]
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
  have tx := low_change b.et b.om oh b.ru b.xu rfl lt tp le (low_eq b.ru g xm xd)
  have ty := low_change b.et b.om oh b.rv
    (show b.v^m=1+(-b.A)*b.T by rw [b.yv];ring) rfl lt tp le (low_eq b.rv g ym yd)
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
  rw [ra,c,ZCyclo.twice x m,b.tx] at tx
  rw [pow_mul (-b.A),pe.neg_pow,←pow_mul,rb,a,ZCyclo.twice y m,b.ty] at ty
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
    exact hm.combine (((w.ls.lo.pow 2).left ((1+b.T)*Cyclo.digit R s.r)).neg)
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

omit [CharP k 2] in
theorem Base.et' (b : Base D x y m) : x^m-D.lf (D.rd x^m) = b.T := by
  rw [D.lf_zp,b.a,b.tx];ring

theorem Second.low (s : Second w n) (od : Odd d) (pj : 0 < j)
    (le : b.t*2^j ≤ D.e)
    (pair : Pair D (D.lf (D.rd x)^d) (D.lf (D.rd y)^d))
    (z : 1+x^(2^j*d)+y^(2^j*d)=0) :
    w.i=1 ∧ Odd s.r := by
  obtain ⟨a,oa,ea⟩ := s.depth_odd
  obtain ⟨ex,ey,l,h,lp,oh,g,e⟩ := b.low od pj le pair z
  have j1 : j=1 := by
    by_contra hj
    have dv : 2 ∣ 2^(j-1) := dvd_pow_self 2 (by omega)
    have d' : 2 ∣ a := by
      rcases e with ⟨_,ee⟩|⟨_,ee⟩ <;>
        rw [ea,mul_assoc] at ee <;>
        rw [Nat.eq_of_mul_eq_mul_left b.tp ee] <;>
        exact dvd_mul_of_dvd_left dv _
    rw [Nat.odd_iff] at oa
    omega
  subst j
  simp only [Nat.sub_self,pow_zero,mul_one,pow_one] at e z
  have da : a=w.d/b.t+1 ∨ a=2*(w.d/b.t)-1 := by
    have ee : w.d/b.t=2^w.i := by rw [←w.hd,Nat.mul_div_cancel_left _ b.tp]
    rw [ee]
    rcases s.slopes with ⟨se,_⟩|⟨se,_⟩
    · left;apply Nat.eq_of_mul_eq_mul_left b.tp
      rw [←ea,mul_add,mul_one,w.hd,se]
    · right;apply Nat.eq_of_mul_eq_mul_left b.tp
      rw [←ea,Nat.mul_sub,mul_one,mul_left_comm,w.hd];omega
  rw [←w.hd,Nat.mul_div_cancel_left _ b.tp] at da
  have dd : a=2*2^l-1 ∨ a=2*2^l+1 := by
    rcases e with ⟨_,e⟩|⟨_,e⟩
    · exact Or.inl (Nat.eq_of_mul_eq_mul_left b.tp (ea.symm.trans e))
    · exact Or.inr (Nat.eq_of_mul_eq_mul_left b.tp (ea.symm.trans e))
  rcases gap_arith s.ip lp (by omega) with il|il
  · have g' : Gap m d w.i h := by rw [il];exact g
    have o := Nat.not_even_iff_odd.mp (fun he => s.no_long oh g' ex ey z (even_iff_two_dvd.mp he))
    have e' := s.slopes.resolve_right (fun f => Nat.not_even_iff_odd.mpr o (even_iff_two_dvd.mpr f.2))
    have a' : a=2^w.i+1 := by
      apply Nat.eq_of_mul_eq_mul_left b.tp
      rw [←ea,mul_add,mul_one,w.hd,e'.1]
    rw [il] at a' ⊢
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^l ≤ 2^1 by rw [pow_one];omega)
    exact ⟨by omega,o⟩
  · have e' : D.e=w.d+b.t := by
      rcases s.slopes with ⟨ee,_⟩|⟨ee,_⟩
      · exact ee
      exfalso
      have a' : a=2*2^w.i-1 := by
        apply Nat.eq_of_mul_eq_mul_left b.tp
        rw [←ea,Nat.mul_sub,mul_one,mul_left_comm,w.hd];omega
      rw [il,pow_succ] at a'
      have := Below.succPow lp
      omega
    exact (s.no_short oh g il lp e' ex ey z).elim

omit [CharP k 2] in
theorem Second.high (s : Second w n)
    (e : D.Lo (b.T^(2^w.i)+w.s^2) D.e)
    (de : 3*w.d=2*D.e) : w.i=1 ∧ Odd s.r := by
  have tp := b.tp
  have twice := s.twice
  have odd : Odd s.r := by
    by_contra no
    have h := s.main 0 (by omega) (by omega)
    rw [add_zero,Cyclo.digit,ite_eq_right (mt Nat.odd_iff.mpr no),one_mul] at h
    have g := (b.et.mul w.ls).le (h.combine (e.left (1+b.T)).neg (by ring) le_rfl le_rfl)
    omega
  have he := s.slopes.resolve_right (fun e => Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr e.2))
  have ii : 2^w.i=2 := by
    apply Nat.eq_of_mul_eq_mul_left b.tp
    rw [w.hd]
    omega
  exact ⟨(Nat.pow_right_injective (by decide : 1<2)) (ii.trans (pow_one 2).symm),odd⟩

omit [CharP k 2] in
theorem Second.aligned (s : Second w n) (ii : w.i=1) (o : Odd s.r)
    (cx : D.rd x^3=1) (cy : D.rd y^3=1) (zn : ZS x y n=0) :
    Aligned D x y m n b.t 1 := by
  have he := (s.slopes.resolve_right
    (fun e => Nat.not_even_iff_odd.mpr o (even_iff_two_dvd.mpr e.2))).1
  have hd := w.hd
  rw [ii,pow_one] at hd
  have tt : 3*b.t=D.e := by omega
  have tp := b.tp
  have ze : ZS x y m=0 := by unfold ZS;rw [b.tx,b.ty];linear_combination b.pair.sum
  refine ⟨⟨b.om,cx,cy,ze,zn,tp,b.et.as_eq b.et'.symm,.inl ⟨tt,?_,(s.r:ℤ),by exact_mod_cast o,?_⟩⟩,
    by omega,?_⟩
  · have e := congrArg D.rd (s.ex.trans b.a.symm)
    simpa [D.rd_zp] using e
  · have g := s.nr;rw [ii] at g; norm_num at g; exact g
  rw [b.et',pow_one]
  have e := s.main 0 (by omega) (by omega)
  have es := w.es
  rw [ii,pow_one] at e es
  rw [add_zero,Cyclo.digit,ite_eq_left (Nat.odd_iff.mp o),zero_mul,add_zero] at e
  have es' : D.Lo (b.T^3+2) (3*b.t+1) := by
    apply (b.et.pow 2).cancel
    exact (D.at_two.lo.mul e).combine ((D.at_two.lo.mul (b.et.lo.pow 3)).neg)
      (by linear_combination -b.T*es) (by omega) (by omega)
  have d2 := D.at_two.lo.mul D.at_two.lo
  exact (es'.combine d2.neg (c:=b.T^3-2) (j:=3*b.t+1)
    (by ring) le_rfl (by omega))

end MSW.Place.ZCyclo
