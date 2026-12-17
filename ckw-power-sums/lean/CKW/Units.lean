module

public import CKW.Local

@[expose] public section

noncomputable section
namespace CKW
variable {a b c : ℕ}

structure Degrees (a b c : ℕ) : Prop where
  ap : 0 < a
  ab : a < b
  bc : b < c
  gcd : (a.gcd b).gcd c = 1

theorem Degrees.mixed (h : Degrees a b c) : ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c) := by
  rintro ⟨ha,hb,hc⟩
  have H := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
  rw [h.gcd] at H
  exact (by decide : ¬3 ∣ 1) H

theorem Degrees.no_minus (h : Degrees a b c) (hd : 6 ∣ a*b*c) {k : Type*} [Field k] [CharP k 3]
    (x : k) (ha : 1+x^a=0) (hb : 1+x^b=0) (hc : 1+x^c=0) : False := by
  have H (j : ℕ) (hj : 1+x^j=0) : (x^2)^j=1 := by
    rw [pow_right_comm,show x^j= -1 by linear_combination hj];ring
  have h1 := pow_gcd_eq_one.mpr ⟨pow_gcd_eq_one.mpr ⟨H a ha,H b hb⟩,H c hc⟩
  rw [h.gcd,pow_one] at h1
  have bad (j : ℕ) (hj : 1+x^j=0) (h2 : 2 ∣ j) : False := by
    obtain ⟨r,rfl⟩ := h2
    rw [pow_mul,h1,one_pow] at hj
    exact (mt (CharP.cast_eq_zero_iff k 3 2).mp (by decide)) (by push_cast;linear_combination hj)
  have h2 := dvd_trans (by decide : 2 ∣ 6) hd
  rw [Nat.prime_two.dvd_mul,Nat.prime_two.dvd_mul] at h2
  rcases h2 with (h'|h')|h'
  · exact bad a ha h'
  · exact bad b hb h'
  · exact bad c hc h'

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 3] [PerfectRing k 3]

theorem Place.integral (D : Place R k) (h : Degrees a b c) (hd : 6 ∣ a*b*c) (x y : R)
    (ha : S x y a=0) (hb : S x y b=0) (hc : S x y c=0) : False := by
  have aux (u v : R) (za : S u v a=0) (zb : S u v b=0) (zc : S u v c=0) : D.rd v ≠ 0 := by
    intro e
    have z (j : ℕ) (hp : 0 < j) (hz : S u v j=0) : 1+D.rd u^j=0 := by
      simpa only [S,map_add,map_pow,map_one,map_zero,e,zero_pow hp.ne',add_zero] using congrArg D.rd hz
    exact h.no_minus hd _ (z _ h.ap za) (z _ (h.ap.trans h.ab) zb)
      (z _ ((h.ap.trans h.ab).trans h.bc) zc)
  have hy := aux x y ha hb hc
  have hx := aux y x (by unfold S at *;linear_combination ha)
    (by unfold S at *;linear_combination hb) (by unfold S at *;linear_combination hc)
  exact D.local_zero hx hy h.ap h.ab h.bc h.mixed (dvd_trans (by decide : 3 ∣ 6) hd) ha hb hc
