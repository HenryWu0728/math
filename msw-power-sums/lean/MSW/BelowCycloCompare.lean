module

public import MSW.BelowCycloOddGap

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T A B P Q u v X Y : R} {j t m d i h n r l N : ℕ}
variable {b : Base D x y m} {w : Window b}

theorem deformation (om : Odd m) (oh : Odd h) (ru : D.rd u=1)
    (ll : D.Lo T l) (nl : N ≤ 2*l) (el : N ≤ D.e+l)
    (uw : D.Lo (u^m-1-T) N) (hn : l ≤ N)
    (eq : Y=X*u^h ∨ X=Y*u^h) :
    D.Lo (Y-X-X*T) N := by
  have ml : D.Lo (u^m-1) l := uw.combine ll (by ring) hn le_rfl
  have ww := (principal_pow D ru om ml oh).sclose uw (by omega : N≤_) le_rfl
  have ul : D.Lo (u^h-1) l := ww.combine ll (by ring) hn le_rfl
  rcases eq with eq|eq
  · exact (ww.left X).as_eq (by rw [eq];ring)
  have g : D.Lo (Y-X-X*(u^h-1)) N :=
    ((ul.pow 2).right Y).neg.combine ((D.at_two.lo.mul ul).right Y).neg
      (by rw [eq];ring) (by omega) el
  exact g.combine (ww.left X) (by ring) le_rfl le_rfl

omit [CharP k 2] [IsDomain R] in
theorem low_eq {v : R} (g : Gap m d i h) (ex : x^m=A*v^m) (ey : x^d=A*v^d) :
    x^(2*d)=x^(2*m)*(v^(2^i*2))^h ∨ x^(2*m)=x^(2*d)*(v^(2^i*2))^h := by
  rw [mul_comm 2 d,mul_comm 2 m,pow_mul x d,pow_mul x m,ex,ey,←pow_mul v]
  rcases g with g|g
  · left
    rw [g,pow_add,show 2^i*2*h=(2^i*h)*2 by ring,pow_mul v (2^i*h)]
    ring
  · right
    rw [g,pow_add,show 2^i*2*h=(2^i*h)*2 by ring,pow_mul v (2^i*h)]
    ring

theorem high_change (oh : Odd h) (ru : D.rd u=1)
    (uu : D.Lo (u-1-2*T) (D.e+D.e))
    (eq : Y=X*u^h ∨ X=Y*u^h) :
    D.Lo (Y-X-2*X*T) (D.e+D.e) := by
  have j : D.Lo (u^1-1-2*T) (D.e+D.e) := by rw [pow_one];exact uu
  exact (deformation (show Odd 1 by decide) oh ru (D.at_two.lo.right T)
    (by omega : D.e+D.e≤2*D.e) le_rfl j (by omega) eq).as_eq (by ring)

omit [CharP k 2] in
theorem Base.coordinates (b : Base D x y m) (ex : D.lf (D.rd x)^d=b.A)
    (ey : D.lf (D.rd y)^d=b.B) :
    x^m=b.A*b.u^m ∧ y^m=b.B*b.v^m ∧ x^d=b.A*b.u^d ∧ y^d=b.B*b.v^d := by
  refine ⟨?_,?_,?_,?_⟩
  · conv => lhs;rw [b.ex,mul_pow,b.a]
  · conv => lhs;rw [b.ey,mul_pow,b.b]
  · conv => lhs;rw [b.ex,mul_pow,ex]
  · conv => lhs;rw [b.ey,mul_pow,ey]

theorem Second.low_high (s : Second w n) (oh : Odd h) (g : Gap m d w.i h)
    (ex : D.lf (D.rd x)^d=b.A) (ey : D.lf (D.rd y)^d=b.B)
    (z : 1+x^(2*d)+y^(2*d)=0) :
    D.Lo (b.T+b.T^2+w.s*(1+b.T^2)+b.T^(2^w.i)*b.T^2) D.e := by
  obtain ⟨xm,ym,xd,yd⟩ := b.coordinates ex ey
  obtain ⟨⟨u,eu,_,wu⟩,⟨v,ev,_,wv⟩⟩ := w.units (h:=0) (by omega) (by omega)
  rw [add_zero,s.ra,s.rb] at wu wv
  have ux := high_change oh (show D.rd (b.u^(2^w.i*2))=1 by simp [b.ru])
    (show D.Lo (b.u^(2^w.i*2)-1-2*u) (D.e+D.e) by
      rw [show b.u^(2^w.i*2)-1-2*u=0 by linear_combination eu]; exact D.lzero _) (low_eq g xm xd)
  have vy := high_change oh (show D.rd (b.v^(2^w.i*2))=1 by simp [b.rv])
    (show D.Lo (b.v^(2^w.i*2)-1-2*v) (D.e+D.e) by
      rw [show b.v^(2^w.i*2)-1-2*v=0 by linear_combination ev]; exact D.lzero _) (low_eq g ym yd)
  let K := (b.A-b.B)*b.T+b.T^2
  have base : 1+x^(2*m)+y^(2*m)=2*K := by
    rw [mul_comm 2 m,pow_mul,pow_mul,b.tx,b.ty]
    unfold K
    linear_combination (b.A+b.B-1)*b.pair.sum-2*b.pair.prod
  have ke : D.Lo (K+x^(2*m)*u+y^(2*m)*v) D.e := by
    apply D.at_two.cancel
    exact ((ux.add vy).neg).as_eq (by linear_combination base-z)
  apply D.vanish.mp
  have e := ke.vanish
  rw [mul_comm 2 m,pow_mul,pow_mul,b.tx,b.ty,map_add,map_add,map_mul,map_mul,wu.eq,wv.eq] at e
  unfold K at e
  have a := congrArg (D.tr D.e) b.pair.sq
  have b' := congrArg (D.tr D.e) b.pair.sq'
  have p := congrArg (D.tr D.e) b.pair.prod
  have sm := congrArg (D.tr D.e) b.pair.sum
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero] at e a b' p sm ⊢
  grind

end MSW.Place.Cyclo
