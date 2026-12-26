module

public import MSW.BelowCycloLowExact

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T u A : R} {i t m d h : ℕ}

/-- Orientation of a nonzero difference, divided by its power of two. -/
def Gap (m d i h : ℕ) := d = m+2^i*h ∨ m = d+2^i*h

theorem gap (om : Odd m) (od : Odd d) (ne : m ≠ d) :
    ∃ i h, 0 < i ∧ Odd h ∧ Gap m d i h := by
  let n := (m-d)+(d-m)
  obtain ⟨i,h,hh,eh⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by unfold n; omega : n ≠ 0) 2 (by decide)
  rw [Nat.odd_iff] at om od
  have ip : 0 < i := by
    by_contra! e
    rw [show i=0 by omega,pow_zero,one_mul] at eh
    unfold n at eh
    omega
  exact ⟨i,h,ip,Nat.odd_iff.mpr (by omega),by unfold Gap; unfold n at eh; omega⟩

theorem delta (et : D.Ex T t) (ru : D.rd u=1) (om : Odd m) (oh : Odd h)
    (um : u^m=1+A*T) (g : Gap m d i h) :
    D.Lo (u^d-u^m-u^m*A^(2^i)*T^(2^i)) (min D.e (2*(t*2^i))) := by
  have hu : D.Lo (u^m-1) t := (et.lo.left A).as_eq (by linear_combination -um)
  have e := principal_pow D ru om hu oh
  have f := powers_congr D i e
  have ww : D.Lo (u^(2^i*h)-1-A^(2^i)*T^(2^i)) (min D.e (2*(t*2^i))) := by
    apply D.vanish.mp
    let N := min D.e (2*(t*2^i))
    by_cases hn : N=0
    · change D.tr N _=0; rw [hn]; exact (D.low _).vanish
    have := D.second_char (show 0 < N by omega) (min_le_left _ _)
    have hq : N ≤ min D.e (min (D.e+t) (2*t)*2^i) := by
      have a : 0 < 2^i := Nat.pow_pos (by decide)
      rcases le_total D.e t with lt|lt
      · have h' := Nat.le_mul_of_pos_right (D.e+t) a
        unfold N; rw [min_eq_left (show D.e+t≤2*t by omega)];omega
      · unfold N; rw [min_eq_right (show 2*t≤D.e+t by omega), mul_assoc]
    have eq := (f.down hq).eq
    rw [um,add_sub_cancel_left,map_pow,map_sub,map_one,sub_pow_expChar_pow,one_pow,←map_pow] at eq
    rw [mul_comm (2^i),pow_mul,←mul_pow,map_sub,map_sub,map_one,eq,sub_self]
  have low : D.Lo (u^(2^i*h)-1) (min D.e (t*2^i)) :=
    ww.combine ((et.lo.pow (2^i)).left (A^(2^i))) (by ring) (by omega) (by omega)
  rcases g with g|g
  · rw [g,pow_add]
    exact (ww.left (u^m)).as_eq (by ring)
  · have g' : u^m=u^d*u^(2^i*h) := by rw [g,pow_add]
    have w := (low.pow 2).right (u^d)
    have z : D.Lo ((u^d-u^m)-u^m*(u^(2^i*h)-1)) (min D.e (2*(t*2^i))) := by
      apply w.neg.combine ((D.at_two.lo.right ((u^(2^i*h)-1)*u^d)).neg) _
        (by omega) (by omega)
      rw [g'];ring
    exact z.combine (ww.left (u^m)) (by ring) le_rfl le_rfl

variable (b : Base D x y m)

theorem Base.delta (oh : Odd h) (ip : 0 < i) (g : Gap m d i h)
    (ex : D.lf (D.rd x)^d = b.A) (ey : D.lf (D.rd y)^d = b.B) :
    D.Lo ((1+x^d+y^d) -
      ((b.A+b.T)*b.B^(2^i)+(b.B-b.T)*b.A^(2^i))*b.T^(2^i))
        (min D.e (2*(b.t*2^i))) := by
  have u := Cyclo.delta b.et b.ru b.om oh b.xu g
  have v := Cyclo.delta b.et b.rv b.om oh
    (show b.v^m=1+(-b.A)*b.T by rw [b.yv];ring) g
  rw [(even_iff_two_dvd.mpr (dvd_pow_self 2 ip.ne')).neg_pow] at v
  have xx : x^d = b.A*b.u^d := by conv => lhs;rw [b.ex,mul_pow,ex]
  have yy : y^d = b.B*b.v^d := by conv => lhs;rw [b.ey,mul_pow,ey]
  apply ((u.left b.A).add (v.left b.B)).as_eq
  rw [xx,yy,b.xu,b.yv]
  linear_combination -b.pair.sum + b.T*b.T^(2^i)*(b.A^(2^i)-b.B^(2^i))*b.pair.prod

end MSW.Place.Cyclo
