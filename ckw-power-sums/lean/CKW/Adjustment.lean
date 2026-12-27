module

public import CKW.Local
public import Mathlib.RingTheory.Henselian

@[expose] public section

noncomputable section
namespace CKW
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {x y : R} {m d j l t : ℕ}
variable [CharP k 3] [PerfectRing k 3]

def Place.Adjust (D : Place R k) : Prop :=
  ∀ {x y : R} {m s : ℕ}, D.rd x ≠ 0 → D.rd y ≠ 0 → ¬3 ∣ m →
    D.Lo (S x y m) (D.prec s) → ∃ Y, Base D x Y m ∧ D.tr (D.prec s) Y = D.tr (D.prec s) y

open Polynomial IsLocalRing

omit [PerfectRing k 3] in
theorem Place.adjust_at (D : Place R k) [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {n : ℕ} (hn : 0 < n)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (hm : ¬3 ∣ m)
    (hz : D.Lo (S x y m) n) : ∃ Y, Base D x Y m ∧ D.tr n Y = D.tr n y := by
  let f : Polynomial R := X^m + Polynomial.C (1+x^m)
  have hmem (a : R) : a ∈ maximalIdeal R ↔ D.rd a = 0 := by
    rw [mem_maximalIdeal,mem_nonunits_iff,← D.un,not_ne_iff]
  have h0 : f.eval y ∈ maximalIdeal R := by
    rw [hmem]
    have e : f.eval y=S x y m := by simp [f,S,add_comm]
    rw [e];exact hz.red hn
  have hu : IsUnit (f.derivative.eval y) := by
    rw [← D.un]
    simp only [f,derivative_add,derivative_X_pow,derivative_C,add_zero,eval_mul,eval_natCast,eval_pow,
      eval_X,map_mul,map_natCast,map_pow]
    exact mul_ne_zero (mt (CharP.cast_eq_zero_iff k 3 _).mp hm) (pow_ne_zero _ hy)
  obtain ⟨Y,hY,hl⟩ := HenselianRing.exists_isRoot h0 (hu.map (Ideal.Quotient.mk _))
  have eq : D.rd Y=D.rd y := by simpa [sub_eq_zero] using (hmem _).mp hl
  have hS : S x Y m=0 := by
    simp only [IsRoot,f,eval_add,eval_pow,eval_X,eval_C] at hY
    rw [S,add_comm];exact hY
  refine ⟨Y,⟨hx,eq ▸ hy,hm,hS⟩,?_⟩
  have hunit : IsUnit (∑ i ∈ Finset.range m, Y^i*y^(m-1-i)) := by
    rw [← D.un]
    simp only [map_sum,map_mul,map_pow,eq,geom_sum₂_self]
    exact mul_ne_zero (mt (CharP.cast_eq_zero_iff k 3 _).mp hm) (pow_ne_zero _ hy)
  apply D.same.mpr
  apply hunit.dvd_mul_left.mp
  rw [geom_sum₂_mul,show Y^m-y^m= -S x y m by unfold S at *;linear_combination hS]
  exact hz.neg

omit [PerfectRing k 3] in
theorem Place.adjust_complete (D : Place R k) [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : D.Adjust := by
  intro x y m s
  exact D.adjust_at (by have := D.deeper s;omega)

omit [CharP k 3] [PerfectRing k 3] in
lemma Place.change_y {Y : R} {n : ℕ} (hy : D.tr n Y=D.tr n y)
    (h : D.Lo (S x y j) n) : D.Lo (S x Y j) n := by
  apply D.vanish.mp
  simpa only [S,map_add,map_pow,hy] using h.vanish

theorem Place.mixed_near {a b c s : ℕ} (corr : D.Adjust) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (ha : ¬3 ∣ a) (hb : 3 ∣ b) (bp : 0 < b) (cp : 0 < c) (hca : c ≠ a) (hcb : c ≠ b)
    (sbc : Separated b c s) (sac : Separated a c s)
    (za : D.Lo (S x y a) (D.prec s)) (zb : D.Lo (S x y b) (D.prec s))
    (zc : D.Lo (S x y c) (D.prec s)) : False := by
  obtain ⟨Y,B,hY⟩ := corr hx hy ha za
  apply B.close_near bp cp hb hca hcb sbc sac _ (change_y hY zb) (change_y hY zc)
  intro l d he hd
  have z := change_y hY zb
  rw [he,S,mul_comm,pow_mul,pow_mul] at z
  exact corr (by rw [map_pow];exact pow_ne_zero _ hx)
    (by rw [map_pow];exact pow_ne_zero _ B.hy) hd z
