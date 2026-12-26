module

public import MSW.BelowCycloBase

@[expose] public section

noncomputable section
namespace MSW.Place
open Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {a b c d : R} {m n j t : ℕ}

theorem Lo.combine (h : D.Lo a m) (g : D.Lo b n) (eq : a+b=c) (l : j≤m) (r : j≤n) :
    D.Lo c j := eq ▸ (h.down l).add (g.down r)

theorem Lo.sclose (h : D.Lo (a-b) n) (g : D.Lo (b-c) m) (l : j≤n) (r : j≤m) :
    D.Lo (a-c) j := h.combine g (by ring) l r

theorem Lo.reverse (h : D.Lo (a-b) n) : D.Lo (b-a) n := by
  rw [← neg_sub]; exact h.neg

theorem Lo.as_eq (h : D.Lo a n) (eq : a = b) : D.Lo b n := eq ▸ h

theorem Ex.as_eq (h : D.Ex a n) (eq : a = b) : D.Ex b n := eq ▸ h

theorem Ex.tie (h : D.Ex a m) (g : D.Ex b n) (e : D.Lo (a+b) j) (l : m < j) :
    m = n := by
  have h' := h.neg.transfer (show D.Lo (b - -a) j from e.as_eq (by ring)) l
  exact h'.unique g

theorem Ex.tie_sub (h : D.Ex a m) (g : D.Ex b n) (e : D.Lo (a-b) j) (l : m < j) :
    m = n := (h.transfer e.reverse l).unique g

theorem Ex.div (h : D.Ex a m) (g : D.Ex b n) (e : a = b*c) : D.Ex c (m-n) := by
  have nc : c ≠ 0 := by intro hc; rw [hc,mul_zero] at e; exact h.ne e
  obtain ⟨j,hj⟩ := D.at_some nc
  have hj' := h.unique ((g.mul hj).as_eq e.symm)
  rw [show m-n=j by omega]
  exact hj

theorem Ex.scale (h : D.Ex a m) (hu : D.rd b ≠ 0) : D.Ex (b*a) m := by
  simpa using (D.at_unit hu).mul h

theorem Ex.scale_right (h : D.Ex a m) (hu : D.rd b ≠ 0) : D.Ex (a*b) m := by
  simpa using h.mul (D.at_unit hu)

namespace Cyclo
variable [CharP k 2]

theorem pow_close (D : Place R k) {u : R} (ru : D.rd u = 1)
    (om : Odd m) (hn : D.Lo (u^m-1) n) :
    D.Lo (u-1) n ∧ D.Lo (u^m-1-(u-1)) (min (D.e+n) (2*n)) := by
  obtain ⟨a,ha⟩ := first (u-1) m
  rw [add_sub_cancel] at ha
  have r : D.rd (u-1) = 0 := by simp [ru]
  have un := (D.un _).mp (show D.rd ((m:R)+(u-1)*a) ≠ 0 by simp [r, cast_odd k om])
  have h : D.Lo (u-1) n := by
    change D.π^n ∣ u-1
    apply un.dvd_mul_right.mp
    exact hn.as_eq (by linear_combination ha)
  refine ⟨h,?_⟩
  obtain ⟨b,hb⟩ := om
  have mb : (m:R)=2*b+1 := by rw [hb];simp
  exact (((D.at_two.lo.right (b:R)).mul h).combine ((h.pow 2).right a)
    (by rw [mb] at ha; linear_combination -ha) (by omega) (by omega))

theorem principal_pow (D : Place R k) {u : R} (ru : D.rd u = 1) (om : Odd m)
    (hn : D.Lo (u^m-1) n) (od : Odd j) :
    D.Lo (u^j-1-(u^m-1)) (min (D.e+n) (2*n)) := by
  obtain ⟨h,hm⟩ := pow_close D ru om hn
  obtain ⟨a,ha⟩ := first (u-1) j
  rw [add_sub_cancel] at ha
  obtain ⟨b,hb⟩ := od
  have mb : (j:R)=2*b+1 := by rw [hb];simp
  have hj : D.Lo (u^j-1-(u-1)) (min (D.e+n) (2*n)) :=
    (((D.at_two.lo.right (b:R)).mul h).combine ((h.pow 2).right a)
      (by rw [mb] at ha; linear_combination -ha) (by omega) (by omega))
  exact hj.sclose hm.reverse le_rfl le_rfl

omit [CharP k 2] in
theorem powers_congr (D : Place R k) (i : ℕ) (h : D.Lo (a-b) n) :
    D.Lo (a^(2^i)-b^(2^i)) (min D.e (n*2^i)) := by
  let m := min D.e (n*2^i)
  have hp : D.tr m ((a-b)^(2^i)) = 0 := ((h.pow _).down (by unfold m; omega)).vanish
  by_cases hz : m=0
  · change D.Lo _ m
    rw [hz]; exact D.low _
  have := D.second_char (show 0<m by omega) (min_le_left _ _)
  rw [map_pow,map_sub,sub_pow_expChar_pow] at hp
  apply D.vanish.mp
  rw [map_sub,map_pow,map_pow]
  exact hp

end Cyclo
end MSW.Place
