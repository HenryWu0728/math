module

public import MSW.BelowCycloShape
public import MSW.Low

@[expose] public section
noncomputable section
namespace MSW.Place.Lift
open Cyclo Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x X u z Z U V : R} {m n d s t : ℕ}

omit [CharP k 2] in
theorem loSum {a b : R} (h : D.Lo (a+b) n) (hb : D.Lo b n) : D.Lo a n := by
  simpa using h.sub hb

omit [CharP k 2] in
theorem square_err {a b : R} (h : D.Lo (a-b) n) (l : D.Lo b s) :
    D.Lo (a^2-b^2) (min (2*n) (D.e+n+s)) := by
  exact (h.pow 2).combine ((D.at_two.lo.mul h).mul l) (by ring) (by omega) (by omega)

omit [CharP k 2] in
theorem fourth_err {a b : R} (h : D.Lo (a-b) n) (l : D.Lo b s) (le : s≤n) :
    D.Lo (a^4-b^4) (min (n+3*s) (4*n)) := by
  have ha : D.Lo a s := by simpa using (h.down le).add l
  have p := ((ha.pow 2).add (l.pow 2)).mul (ha.add l)
  exact (h.mul p).as_eq (show (a-b)*((a^2+b^2)*(a+b)) = a^4-b^4 by ring)
    |>.down (by omega)

omit [CharP k 2] in
theorem fourth (l : D.Lo (u-1) s) :
    D.Lo (u^4-1-(u-1)^4) (min (D.e*2+s) (D.e+2*s)) := by
  exact ((D.at_two.lo.pow 2).mul l).combine
    ((D.at_two.lo.mul (l.pow 2)).right (2*(u-1)+3)) (by ring) (by omega) (by omega)

theorem odd_four (om : Odd m) (ru : D.rd u = 1) (hs : D.Lo (u^m-1) s)
    (om' : Odd d) (et : D.e = 3*t) (st : t ≤ s) :
    D.Lo (u^(4*d)-1-(u^m-1)^4) (s+4*t+(if t=s then 0 else 1)) := by
  have ep := D.ep
  have l := principal_pow D ru om hs om'
  have r : D.Lo (u^d-1) s := by
    simpa using (l.down (show s ≤ min (D.e+s) (2*s) by omega)).add hs
  rw [mul_comm 4 d,pow_mul]
  by_cases e : t=s
  · rw [ite_eq_left e]
    have h := fourth_err l hs (by omega)
    by_cases ht : s=0
    · rw [ht] at e
      simp only [e,ht,Nat.zero_add,Nat.mul_zero]
      exact D.low _
    exact (fourth r).sclose h (by omega) (by omega)
  · rw [ite_eq_right e]
    exact (fourth r).sclose (fourth_err l hs (by omega)) (by omega) (by omega)

theorem fourth_exact (om : Odd m) (ru : D.rd u = 1) (hs : D.Lo (u^m-1) t)
    (om' : Odd d) (et : D.e = 3*t) (pt : 0<t) :
    D.Lo (u^(4*d)-1-(u^m-1)^4) (4*t+1) := by
  exact (odd_four om ru hs om' et le_rfl).down (by omega)

theorem even_two (om : Odd m) (ru : D.rd u=1) (hs : D.Lo (u^m-1) s)
    (od : Odd d) (et : 3*t=D.e) (st : t<s)
    (vu : D.Lo (V-U^2) (2*t)) :
    D.Lo (V*(u^(2*d)-1) - (2*V*(u^m-1)+(U*(u^m-1))^2)) (D.e+s+1) := by
  have ep := D.ep
  have l := principal_pow D ru om hs od
  have a := (D.at_two.lo.mul l).left V
  have b := (square_err l hs).left V
  have c := vu.mul (hs.pow 2)
  rw [Nat.mul_comm 2 d,pow_mul]
  refine (((a.down ?_).add (b.down ?_)).add (c.down ?_)).as_eq (by ring) <;> omega

theorem even_four (om : Odd m) (ru : D.rd u=1) (hs : D.Lo (u^m-1) s)
    (d : ℕ) (et : 3*t=2*D.e) (st : t<s)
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
  obtain ⟨b,hb⟩ := Cyclo.normalize D g d
  let c := (d:R)-1+2*b
  refine ⟨g+g^2*c,by rw [pow_mul,eg,hb]; unfold c; ring,?_⟩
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

end MSW.Place.Lift
