module

public import MSW.ZCycloLow
public import MSW.ZRaw

/-!
High powers of two. For `t = v(T)` and `e = v(2)`, choose the last index
`i` with `d = t * 2^i < e`. The quotient `s = (T^(2^i))^2 / 2` is integral
and determines the correction term in `Window.high`.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y A B P Q W T s u z : R} {j i t h d : ℕ} {m n : ℤ}

theorem high_power (ru : D.rd u = 1) (om : Odd m)
    (et : D.Ex T t) (hd : t*(2^i) = d) (de : d < D.e) (ed : D.e ≤ 2*d)
    (_hh : 2*h ≤ d) (fh : h ≤ 2*d-D.e)
    (es : (T^(2^i))^2 = 2*s)
    (exp : ∃ r : R, D.Lo r h ∧ (u^m)^(2^i) = 1+A*T^(2^i)+2*r)
    (ab : A^2 = B) :
    ∃ w : R, u^(2^i*2) = 1+2*w ∧ D.Lo w (2*d-D.e) ∧
      D.Lo (w-(A*T^(2^i)+B*s)) (D.e+h) := by
  have tq : D.Ex (T^(2^i)) d := by rw [←hd]; exact et.pow _
  have ls : D.Ex s (2*d-D.e) := by
    rw [mul_comm 2 d]; exact (tq.pow 2).div D.at_two es
  obtain ⟨r,hr,er⟩ := exp
  let V := A*T^(2^i)+B*s
  let f := 2*d-D.e
  have lv : D.Lo V f := ((tq.lo.left _).down (by unfold f; omega)).add (ls.lo.left _)
  have cross : D.Lo ((u^(2^i*2))^m-1-2*V) (D.e+(D.e+h)) := by
    rw [←zp_comm, pow_mul, er]
    apply ((D.at_two.lo.mul (D.at_two.lo.mul hr)).right (1+A*T^(2^i)+r)).as_eq
    unfold V
    rw [←ab]
    linear_combination -A^2*es
  have bound : D.Lo ((u^(2^i*2))^m-1) (D.e+f) :=
    cross.combine (D.at_two.lo.mul lv) (by ring) (by unfold f;omega) le_rfl
  obtain ⟨low,diff⟩ := pow_close D (by rw [map_pow,ru,one_pow] : D.rd (u^(2^i*2)) = 1) om bound
  obtain ⟨w,ew⟩ := D.at_two.dvd (low.down (Nat.le_add_right _ _))
  refine ⟨w, by linear_combination ew, D.at_two.cancel (low.as_eq ew),?_⟩
  apply D.at_two.cancel
  exact cross.combine diff.neg (by linear_combination ew) le_rfl (by unfold f; omega)

theorem step (pair : Pair D A B) (tq : D.Ex T d) (ls : D.Ex s (2*d-D.e))
    (ed : D.e ≤ 2*d) (hh : 2*h≤d) (fh : h≤2*d-D.e)
    (lw : D.Lo W (2*d-D.e)) (ww : D.Lo (W-(A*T+B*s)) (D.e+h))
    (n : ℤ) :
    ∃ v : R, (1+2*W)^n = 1+2*n*v ∧
      D.Lo (v-(A*(T+digit R n*s^2)+B*s)) (D.e+h) := by
  obtain ⟨w,ew⟩ := normalize D W n
  obtain ⟨z,ez⟩ := digit_mod n w
  rw [ez] at ew
  refine ⟨_,ew,?_⟩
  have u := correction pair tq ls ed hh fh ww
  have v := ww.add (u.left (digit R n))
  exact v.combine ((D.at_two.lo.mul (lw.pow 2)).right z) (by ring) le_rfl (by omega)

structure Window (b : Base D x y m) where
  i : ℕ
  d : ℕ
  s : R
  hd : b.t*2^i = d
  de : d < D.e
  ed : D.e ≤ 2*d
  es : (b.T^(2^i))^2 = 2*s

variable {b : Base D x y m} (w : Window b)

omit [CharP k 2] in
theorem window (b : Base D x y m) (lt : b.t < D.e) : Nonempty (Window b) := by
  have e : ∃ j : ℕ, D.e ≤ b.t*2^j :=
    ⟨D.e,(Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ b.tp)⟩
  let j := Nat.find e
  have ej : D.e ≤ b.t*2^j := Nat.find_spec e
  have hh : ∀ k < j, ¬ D.e ≤ b.t*2^k := fun k h => Nat.find_min e h
  let i := j-1
  let d := b.t*2^i
  have jp : 0 < j := Nat.pos_of_ne_zero (by intro h;rw [h,pow_zero,mul_one] at ej;omega)
  have de : d < D.e := Nat.lt_of_not_ge (hh i (by unfold i;omega))
  have ed : D.e ≤ 2*d := by
    unfold d i
    rw [mul_left_comm,←pow_succ',Nat.sub_add_cancel jp]
    exact ej
  obtain ⟨s,es⟩ := D.at_two.dvd (((b.et.pow (2^i)).pow 2).lo.down
    (by change D.e ≤ d*2;omega))
  exact ⟨⟨i,d,s,rfl,de,ed,es⟩⟩

omit [CharP k 2] in
theorem Window.tq : D.Ex (b.T^(2^w.i)) w.d := by rw [←w.hd];exact b.et.pow _

omit [CharP k 2] in
theorem Window.ls : D.Ex w.s (2*w.d-D.e) := by
  rw [mul_comm 2 w.d]
  exact (w.tq.pow 2).div D.at_two w.es

omit [CharP k 2] in
theorem Window.dp : 0 < w.d := by rw [←w.hd];exact Nat.mul_pos b.tp (Nat.pow_pos (by decide))

theorem Window.units (hh : 2*h ≤ w.d) (fh : h ≤ 2*w.d-D.e) :
    (∃ W : R, b.u^(2^w.i*2) = 1+2*W ∧ D.Lo W (2*w.d-D.e) ∧
        D.Lo (W-(b.B^(2^w.i)*b.T^(2^w.i)+b.A^(2^w.i)*w.s)) (D.e+h)) ∧
    (∃ W : R, b.v^(2^w.i*2) = 1+2*W ∧ D.Lo W (2*w.d-D.e) ∧
        D.Lo (W-(b.A^(2^w.i)*b.T^(2^w.i)+b.B^(2^w.i)*w.s)) (D.e+h)) := by
  have p := b.pair.pair_pow w.i
  exact ⟨high_power b.ru b.om b.et w.hd w.de w.ed hh fh w.es
    (by rw [b.xu]; exact half b.et b.B w.hd w.de hh) p.sq',
    high_power b.rv b.om b.et w.hd w.de w.ed hh fh w.es
    (by rw [b.yv]; exact half_signed b.et b.A w.hd w.de hh) p.sq⟩

variable [CharZero R]

omit [IsDomain R] [CharZero R] in
theorem highmul (a : R) (i : ℕ) (m : ℤ) :
    a^((2:ℤ)^i*2*m)=(a^(2^i*2))^m := by
  simpa using zp_nat_mul a (2^i*2) m

theorem Window.high (hh : 2*h ≤ w.d) (fh : h ≤ 2*w.d-D.e)
    (pq : Pair D P Q) (rz : D.rd z=0) (np : n≠0)
    (ze : 1+(P+z)*b.u^(2^w.i*2*n)+(Q-z)*b.v^(2^w.i*2*n)=0) :
    P=b.B^(2^w.i) ∧ Q=b.A^(2^w.i) ∧
      D.Lo ((1+z)*(b.T^(2^w.i)+digit R n*w.s^2)+z*w.s) (D.e+h) := by
  obtain ⟨⟨u,eu,lu,wu⟩,⟨v,ev,lv,wv⟩⟩ := w.units hh fh
  have ab := b.pair.pair_pow w.i
  obtain ⟨r,er,wr⟩ := step ab.swap w.tq w.ls w.ed hh fh lu wu n
  obtain ⟨s',es,ws⟩ := step ab w.tq w.ls w.ed hh fh lv wv n
  rw [highmul b.u,highmul b.v,eu,ev,er,es] at ze
  have eq : (P+z)*r+(Q-z)*s'=0 := by
    apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne (Int.cast_ne_zero (α:=R).mpr np))
    linear_combination ze-pq.sum
  refine oriented pq ab w.de w.ed fh rz w.ls ?_ ?_
  · exact (w.tq.lo.down (by have := w.de;omega)).add
      (((w.ls.lo.pow 2).left _).down (by omega))
  · exact (((wr.left (P+z)).add (ws.left (Q-z))).neg).as_eq (by linear_combination -eq)

theorem Base.lowest (b : Base D x y m) (np : n≠0) (en : 2 ∣ n)
    (pair : Pair D (D.lf (D.rd x)^n) (D.lf (D.rd y)^n)) (z : 1+x^n+y^n=0) :
    b.t < D.e := by
  by_contra! le
  have r : D.Lo (b.u^m-1) D.e :=
    ((b.et.lo.left b.B).down le).as_eq (by rw [b.xu];ring)
  have s : D.Lo (b.v^m-1) D.e :=
    ((b.et.lo.left (-b.A)).down le).as_eq (by rw [b.yv];ring)
  obtain ⟨U,eU⟩ := D.at_two.dvd (pow_close D b.ru b.om r).1
  obtain ⟨V,eV⟩ := D.at_two.dvd (pow_close D b.rv b.om s).1
  have u : b.u=1+2*U := by linear_combination eU
  have v : b.v=1+2*V := by linear_combination eV
  have zm : 1+b.A*(1+2*U)^m+b.B*(1+2*V)^m=0 := by
    rw [←u,←v,b.xu,b.yv]
    linear_combination b.pair.sum
  have om := Int.odd_iff.mp b.om
  obtain ⟨C,F,c,f,e⟩ := raw b.pair (odd_ne b.om) zm
  have zn : 1+D.lf (D.rd x)^n*(1+2*U)^n+D.lf (D.rd y)^n*(1+2*V)^n=0 := by
    rw [←u,←v,←zp_mul,←zp_mul,←b.ex,←b.ey]
    exact z
  obtain ⟨G,H,g,h,e'⟩ := raw pair np zn
  simp [digit,om] at c f
  simp [digit,show n%2≠1 by omega] at g h
  have uz := unequal b.pair pair c f g h e e'
  have eq := b.xu
  rw [u,uz,mul_zero,add_zero,zp_one] at eq
  exact mul_ne_zero ((D.un _).mp b.pair.nb).ne_zero b.et.ne (by linear_combination -eq)

end MSW.Place.ZCyclo
