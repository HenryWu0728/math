module

public import MSW.DoubleShared

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T Z L M : R} {A B : k} {m d i t h j n q : ℕ}

def delta (x : R) := x-D.lf (D.rd x)

omit [CharP k 2] [PerfectRing k 2] in
lemma modTwo {x : R} (h : (2:R) ∣ x) : D.Lo x D.e := (D.at_two.lo : D.π^D.e ∣ (2:R)).trans h

lemma axis (hm : Odd m) (hx : D.rd x ≠ 0) (rt : D.rd T=0)
    (tx : D.tr D.e (x^m-D.lf (D.rd x^m)) = D.tr D.e T)
    (eq : T^(2^(i+1))=2*Z) :
    ∃ L, x^(2^(i+1)) = D.lf (D.rd x^(2^(i+1)))*(1+2*L) ∧
      D.rd L*(D.rd x^m)^(2^(i+1)) = D.rd Z ∧
      D.Lo (delta D L * D.lf ((D.rd x^m)^(2^(i+1))) -
        (delta D Z + D.lf ((D.rd x^m)^(2^i))*T^(2^i))) D.e := by
  obtain ⟨u,L,ex,eu,lx⟩ := Window.half_pow D hm hx tx (i:=i) rfl (pow_succ 2 i) eq
  have l : D.Lo (L * D.lf ((D.rd x^m)^(2^(i+1))) -
      (Z + D.lf ((D.rd x^m)^(2^i))*T^(2^i))) D.e := by
    apply D.same.mp
    rw [map_mul,map_add,map_mul,map_pow (D.tr D.e),D.to_co le_rfl,D.to_co le_rfl]
    unfold C at lx
    rw [mul_pow] at lx
    simpa only [map_pow] using lx
  have r := l.red D.ep
  simp only [map_sub,map_mul,map_add,map_pow,rd_lf,rt,zero_pow (by positivity : 2^i ≠ (0:ℕ)),
    mul_zero,add_zero,sub_eq_zero] at r
  refine ⟨L,?_,r,?_⟩
  · conv_lhs => rw [ex,mul_pow,eu]
    rw [map_pow]
  · unfold delta
    rw [← r,map_mul D.lf]
    exact l.as_eq (by ring)

structure Level (x y T Z : R) (m i : ℕ) (L M : R) : Prop where
  left : x^(2^(i+1)) = D.lf (D.rd x^(2^(i+1)))*(1+2*L)
  right : y^(2^(i+1)) = D.lf (D.rd y^(2^(i+1)))*(1+2*M)
  left0 : D.rd L*(D.rd x^m)^(2^(i+1)) = D.rd Z
  right0 : D.rd M*(D.rd y^m)^(2^(i+1)) = D.rd Z
  xl : D.Lo (delta D L * D.lf ((D.rd x^m)^(2^(i+1))) -
    (delta D Z + D.lf ((D.rd x^m)^(2^i))*T^(2^i))) D.e
  yl : D.Lo (delta D M * D.lf ((D.rd y^m)^(2^(i+1))) -
    (delta D Z + D.lf ((D.rd y^m)^(2^i))*T^(2^i))) D.e

lemma level (hm : Odd m) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : S x y m = 0)
    (eq : (x^m-D.lf (D.rd x^m))^(2^(i+1))=2*Z) :
    ∃ L M, Level D x y (x^m-D.lf (D.rd x^m)) Z m i L M := by
  have rt : D.rd (x^m-D.lf (D.rd x^m))=0 := by simp
  have e : 1+D.tr D.e (x^m)+D.tr D.e (y^m)=0 := by
    simpa only [S,map_add,map_one,map_zero] using congrArg (D.tr D.e) zm
  have ht : D.tr D.e (y^m-D.lf (D.rd y^m)) = D.tr D.e (x^m-D.lf (D.rd x^m)) := by
    have h := congrArg D.C (D.odd_sum zm)
    rw [map_add,map_one] at h
    unfold C at h
    rw [map_sub,map_sub,D.to_co le_rfl,D.to_co le_rfl]
    grind
  obtain ⟨L,a,b,c⟩ := axis D hm hx rt rfl eq
  obtain ⟨M,f,g,h⟩ := axis D hm hy rt ht eq
  exact ⟨L,M,a,f,b,g,c,h⟩

omit [CharP k 2] [PerfectRing k 2] in
lemma Level.eval (lv : Level D x y T Z m i L M) (zn : S x y (2^(i+1)*n) = 0) :
    1 + D.lf (D.rd x^(2^(i+1)*n))*(1+2*L)^n +
      D.lf (D.rd y^(2^(i+1)*n))*(1+2*M)^n=0 := by
  unfold S at zn
  rw [pow_mul,pow_mul,lv.left,lv.right,mul_pow,mul_pow,← map_pow D.lf,← map_pow D.lf,
    ← pow_mul,← pow_mul] at zn
  exact zn

lemma line (ha : A+B=1) (hn : Odd n)
    (e : 1 + D.lf A*(1+2*L)^n + D.lf B*(1+2*M)^n=0) :
    D.Lo (D.lf A * delta D L + D.lf B * delta D M) D.e := by
  obtain ⟨c,hc,_⟩ := D.odd_carry ha
  obtain ⟨l,el⟩ := odd_principal_pow hn L
  obtain ⟨b,eb⟩ := odd_principal_pow hn M
  rw [el,eb] at e
  have hr : c + D.lf A*(L+2*l) + D.lf B*(M+2*b) = 0 := by
    apply mul_left_cancel₀ D.at_two.ne
    linear_combination e - hc
  have hu : D.Unram c := by
    apply Unram.half
    rw [←hc]
    exact ((Teich.one.unram.add (D.unram_lift _)).add (D.unram_lift _))
  have rt := congrArg D.rd hr
  simp only [map_add,map_mul,rd_lf,map_ofNat,CharTwo.two_eq_zero,zero_mul,add_zero,map_zero] at rt
  have rc := congrArg (D.tr D.e) hr
  rw [map_add,map_add,(modTwo D hu.two).eq] at rc
  apply D.vanish.mp
  have hh := congrArg D.C rt
  simp only [map_add,map_mul,map_zero,C] at hh
  simp only [map_add,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul,add_zero,map_zero,
    D.to_co le_rfl] at rc
  simp only [delta,map_add,map_mul,map_sub,D.to_co le_rfl]
  linear_combination rc-hh

lemma Level.cyline [CharZero R] (lv : Level D x y T Z m i L M)
    (zn : S x y (2^(i+1)*n) = 0)
    (cc : 1+D.rd x^(2^(i+1)*n)*D.rd y^(2^(i+1)*n)=0)
    (np : 0<n) (l : D.Lo (delta D L) t) (r : D.Lo (delta D M) t)
    (et : h ≤ D.e) (tt : h ≤ 2*t) :
    D.Lo (D.lf (D.rd x^(2^(i+1)*n))*delta D L +
      D.lf (D.rd y^(2^(i+1)*n))*delta D M) h := by
  let a := D.rd x^(2^(i+1)*n)
  let b := D.rd y^(2^(i+1)*n)
  obtain ⟨_,_,hc⟩ := D.odd_cube (D.odd_sum zn) cc
  have hi := lv.eval D zn
  obtain ⟨u,hu⟩ := Cyclo.normalize D L n
  obtain ⟨v,hv⟩ := Cyclo.normalize D M n
  rw [hu,hv] at hi
  have hh : D.lf a*(L+L^2*((n:R)-1+2*u))+D.lf b*(M+M^2*((n:R)-1+2*v))=0 := by
    apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne (Nat.cast_ne_zero (R:=R).mpr np.ne'))
    unfold a b
    linear_combination hi-hc
  have hs := congrArg D.rd hh
  simp only [map_add,map_mul,map_pow,map_sub,map_natCast,map_one,map_ofNat,map_zero,
    rd_lf,CharTwo.two_eq_zero,zero_mul,add_zero] at hs
  by_cases he : h=0
  · rw [he]; exact D.low _
  have : CharP (D.Layer h) 2 := D.second_char (by omega) et
  have hl := ((l.pow 2).down (show h ≤ t*2 by omega)).vanish
  have hr := ((r.pow 2).down (show h ≤ t*2 by omega)).vanish
  simp only [delta,map_pow,map_sub,D.to_co et] at hl hr
  rw [sub_pow_expChar] at hl hr
  have hs' := congrArg (D.co et) hs
  have hh' := congrArg (D.tr h) hh
  simp only [map_add,map_mul,map_pow,map_sub,map_natCast,map_one,map_ofNat,map_zero,
    D.to_co et,CharTwo.two_eq_zero,zero_mul,add_zero] at hs' hh'
  apply D.vanish.mp
  change D.tr h (D.lf a*delta D L+D.lf b*delta D M)=0
  simp only [delta,map_add,map_mul,map_sub,D.to_co et]
  linear_combination hh' - hs' - (D.co et a)*((n:D.Layer h)-1)*hl -
    (D.co et b)*((n:D.Layer h)-1)*hr

omit [CharP k 2] [PerfectRing k 2] in
lemma lowDelta (hx : A ≠ 0) (et : n ≤ D.e)
    (eq : D.Lo (delta D L * D.lf A - (delta D Z + D.lf B*T^q)) D.e)
    (z : D.Lo (delta D Z) n) (l : D.Lo (T^q) n) : D.Lo (delta D L) n := by
  have hu := (D.un _).mp (by simpa : D.rd (D.lf A) ≠ 0)
  exact hu.dvd_mul_right.mp (by simpa [Lo] using (eq.down et).add (z.add (l.left (D.lf B))))

end MSW.Place.Double
