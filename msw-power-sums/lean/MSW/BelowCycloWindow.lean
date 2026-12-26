module

public import MSW.BelowCycloLow

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T A B P Q s z : R} {j t m d i h n : ℕ}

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

omit [CharP k 2] [CharZero R] in
theorem oriented (pq : Pair D P Q) (ab : Pair D A B)
    (de : d<D.e) (ed : D.e≤2*d) (fh : h≤2*d-D.e)
    (rz : D.rd z=0) (ls : D.Ex s (2*d-D.e)) (lt : D.Lo T (2*d-D.e))
    (e : D.Lo ((P+z)*(B*T+A*s)+(Q-z)*(A*T+B*s)) (D.e+h)) :
    P=B ∧ Q=A ∧ D.Lo ((1+z)*T+z*s) (D.e+h) := by
  have lz := D.small rz
  rcases ab.compare pq with ⟨pa,qb⟩|⟨pa,qb⟩
  · exfalso
    rw [pa,qb] at e
    have h₂ := D.at_two.lo.mul lt
    have h₃ := (lz.mul (lt.sub ls.lo)).right (B-A)
    have h₄ : D.Lo s (2*d-D.e+1) := by
      apply (h₂.combine h₃ (c:=2*T+z*(T-s)*(B-A)) (j:=2*d-D.e+1) (by ring)
        (by omega) (by omega)).combine e.neg _ le_rfl (by omega)
      linear_combination -2*T*ab.prod-s*(ab.sq+ab.sq'+ab.sum)
    have := ls.le h₄
    omega
  refine ⟨pa,qb,?_⟩
  rw [pa,qb] at e
  have h₁ := D.at_two.lo.mul (ls.lo.add ((lt.left (1+B)).left z))
  have h₂ := (D.at_two.lo.mul ls.lo).right (z*B)
  apply (h₁.sub h₂).combine e.neg _ (by omega) le_rfl
  linear_combination -T*(ab.sq+ab.sq'+ab.sum)-2*s*ab.prod + z*(T-s)*ab.sum

theorem Window.high (hh : 2*h ≤ w.d) (fh : h ≤ 2*w.d-D.e)
    (pq : Pair D P Q) (rz : D.rd z=0) (np : 0<n)
    (ze : 1+(P+z)*b.u^(2^w.i*2*n)+(Q-z)*b.v^(2^w.i*2*n)=0) :
    P=b.B^(2^w.i) ∧ Q=b.A^(2^w.i) ∧
      D.Lo ((1+z)*(b.T^(2^w.i)+digit R n*w.s^2)+z*w.s) (D.e+h) := by
  obtain ⟨⟨u,eu,lu,wu⟩,⟨v,ev,lv,wv⟩⟩ := w.units hh fh
  have ab := b.pair.pair_pow w.i
  obtain ⟨r,er,wr⟩ := step ab.swap w.tq w.ls w.ed hh fh lu wu n
  obtain ⟨s',es,ws⟩ := step ab w.tq w.ls w.ed hh fh lv wv n
  rw [pow_mul b.u,pow_mul b.v,eu,ev,er,es] at ze
  have eq : (P+z)*r+(Q-z)*s'=0 := by
    apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne (Nat.cast_ne_zero (R:=R).mpr np.ne'))
    linear_combination ze-pq.sum
  refine oriented pq ab w.de w.ed fh rz w.ls ?_ ?_
  · exact (w.tq.lo.down (by have := w.de;omega)).add
      (((w.ls.lo.pow 2).left _).down (by omega))
  · exact (((wr.left (P+z)).add (ws.left (Q-z))).neg).as_eq (by linear_combination -eq)

end MSW.Place.Cyclo
