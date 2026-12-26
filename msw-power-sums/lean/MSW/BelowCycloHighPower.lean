module

public import MSW.BelowCycloDepth

@[expose] public section

/-! For the last low power q, the normalized first high power is the
sum of two terms. The precision includes a half-level for comparison. -/
noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {T s u A B W : R} {i t m d h n : ℕ}

omit [CharP k 2] in
theorem half (et : D.Ex T t) (a : R) (hd : t*(2^i) = d) (de : d < D.e)
    (hh : 2*h ≤ d) :
    ∃ r : R, D.Lo r h ∧ (1+a*T)^(2^i) = 1+a^(2^i)*T^(2^i)+2*r := by
  by_cases hi : i=0
  · rw [hi]; exact ⟨0,D.lzero _,by simp⟩
  obtain ⟨r,e⟩ := two_terms 1 (a*T) (show 0 < i by omega)
  refine ⟨(a*T)^(2^(i-1))+2*r,?_,?_⟩
  · have hh' : 2*(t*2^(i-1)) = d := by
      rw [←hd, mul_left_comm,←pow_succ',Nat.sub_add_cancel (by omega)]
    exact (((et.lo.left a).pow _).down (by omega)).add ((D.at_two.lo.right _).down (by omega))
  · rw [e,one_pow, one_mul, mul_pow a T (2^i)]
    ring

omit [CharP k 2] in
theorem half_signed (et : D.Ex T t) (a : R) (hd : t*(2^i) = d) (de : d < D.e)
    (hh : 2*h ≤ d) :
    ∃ r : R, D.Lo r h ∧ (1-a*T)^(2^i) = 1+a^(2^i)*T^(2^i)+2*r := by
  by_cases hi : i=0
  · rw [hi]
    exact ⟨-a*T,(et.lo.left _).down (by simp [hi] at hd; omega),by simp;ring⟩
  obtain ⟨r,hr,e⟩ := half et (-a) hd de hh
  have pe : Even (2^i) := even_iff_two_dvd.mpr (dvd_pow_self 2 hi)
  rw [pe.neg_pow, neg_mul,←sub_eq_add_neg] at e
  exact ⟨r,hr,e⟩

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
    rw [pow_right_comm, pow_mul, er]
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

omit [CharP k 2] in
theorem correction (pair : Pair D A B)
    (tq : D.Ex T d) (_ls : D.Ex s (2*d-D.e)) (ed : D.e ≤ 2*d) (hh : 2*h≤d) (fh : h≤2*d-D.e)
    (ww : D.Lo (W-(A*T+B*s)) (D.e+h)) :
    D.Lo (W^2-A*s^2) (D.e+h) := by
  have w₂ : D.Lo (W^2-(A*T+B*s)^2) (D.e+h) :=
    (ww.right (W+(A*T+B*s))).as_eq (by ring)
  have v₂ : D.Lo ((A*T+B*s)^2-A*s^2) (D.e+h) := by
    apply ((tq.lo.pow 2).left (A^2)).combine ((D.at_two.lo.mul tq.lo).right (A*B*s))
    · linear_combination -s^2*pair.sq'
    · omega
    · omega
  exact w₂.sclose v₂ le_rfl le_rfl

/-- c is zero for an odd multiple and one for an even multiple. -/
def digit (R : Type*) [CommRing R] (n : ℕ) : R := if n%2=1 then 0 else 1

omit [IsDomain R] in
theorem digit_mod (n : ℕ) (w : R) :
    ∃ z : R, (n:R)-1+2*w = digit R n + 2*z := by
  unfold digit
  split
  · rename_i h
    obtain ⟨b,hb⟩ := Nat.odd_iff.mpr h
    exact ⟨b+w,by rw [hb,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one];ring⟩
  · rename_i h
    obtain ⟨b,hb⟩ : 2 ∣ n := by omega
    exact ⟨b-1+w,by rw [hb,Nat.cast_mul,Nat.cast_ofNat];ring⟩

theorem step (pair : Pair D A B) (tq : D.Ex T d) (ls : D.Ex s (2*d-D.e))
    (ed : D.e ≤ 2*d) (hh : 2*h≤d) (fh : h≤2*d-D.e)
    (lw : D.Lo W (2*d-D.e)) (ww : D.Lo (W-(A*T+B*s)) (D.e+h))
    (n : ℕ) :
    ∃ v : R, (1+2*W)^n = 1+2*n*v ∧
      D.Lo (v-(A*(T+digit R n*s^2)+B*s)) (D.e+h) := by
  obtain ⟨w,ew⟩ := normalize D W n
  obtain ⟨z,ez⟩ := digit_mod n w
  rw [ez] at ew
  refine ⟨_,ew,?_⟩
  have u := correction pair tq ls ed hh fh ww
  have v := ww.add (u.left (digit R n))
  exact v.combine ((D.at_two.lo.mul (lw.pow 2)).right z) (by ring) le_rfl (by omega)

end MSW.Place.Cyclo
