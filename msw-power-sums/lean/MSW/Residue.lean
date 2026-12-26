module

public import MSW.Depth
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section

noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k)

abbrev Layer (n : ℕ) := R ⧸ Ideal.span ({D.π^n} : Set R)
def tr (n : ℕ) : R →+* D.Layer n := Ideal.Quotient.mk _

theorem same {n : ℕ} {x y : R} : D.tr n x = D.tr n y ↔ D.Lo (x-y) n :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton
theorem vanish {n : ℕ} {x : R} : D.tr n x = 0 ↔ D.Lo x n :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

variable {D} {n m : ℕ} {x y : R}
theorem Lo.vanish (h : D.Lo x n) : D.tr n x = 0 := D.vanish.mpr h
theorem Lo.eq (h : D.Lo (x-y) n) : D.tr n x = D.tr n y := D.same.mpr h
theorem Ex.of_tr (h : D.Ex x n) (he : D.tr m x = D.tr m y) (lt : n < m) :
    D.Ex y n := h.transfer (D.same.mp he.symm) lt
theorem Lo.of_tr (h : D.Lo x n) (he : D.tr n x = D.tr n y) :
    D.Lo y n := D.vanish.mp (he.symm.trans h.vanish)

theorem Lo.square (h : D.Lo (x-y) (n+1)) : D.Lo (x^2-y^2) (n+2) := by
  rw [show x^2-y^2 = (x-y)^2 + 2*(x-y)*y by ring]
  exact ((h.pow 2).down (by omega)).add
    (((D.at_two.lo.mul h).right y).down (by have := D.ep; omega))

theorem Lo.grow (h : D.Lo (x-y) 1) (i : ℕ) : D.Lo (x^(2^i)-y^(2^i)) (i+1) := by
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ,pow_mul,pow_mul]; exact ih.square

variable (D)
theorem second_char (hn : 0 < n) (he : n ≤ D.e) : CharP (D.Layer n) 2 := by
  have : Nontrivial (D.Layer n) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    rw [Ne,Ideal.span_singleton_eq_top]
    intro h
    exact D.notunit (isUnit_iff_dvd_one.mpr ((dvd_pow_self D.π hn.ne').trans (isUnit_iff_dvd_one.mp h)))
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [← map_natCast (D.tr n)]
  exact (D.at_two.lo.down he).vanish

instance : CharP (D.Layer D.e) 2 := D.second_char D.ep le_rfl

variable [CharP k 2] [PerfectRing k 2]

theorem lift_add (x y : k) : D.tr D.e (D.lf (x+y)) = D.tr D.e (D.lf x) + D.tr D.e (D.lf y) := by
  obtain ⟨a,rfl⟩ := (iterateFrobeniusEquiv k 2 D.e).surjective x
  obtain ⟨b,rfl⟩ := (iterateFrobeniusEquiv k 2 D.e).surjective y
  change D.tr D.e (D.lf (a^(2^D.e)+b^(2^D.e))) =
    D.tr D.e (D.lf (a^(2^D.e))) + D.tr D.e (D.lf (b^(2^D.e)))
  have h := ((D.small (x:=D.lf (a+b)-(D.lf a+D.lf b)) (by simp)).grow D.e).down
    (Nat.le_succ D.e)
  rw [← add_pow_expChar_pow, map_pow D.lf, map_pow D.lf, map_pow D.lf, h.eq]
  simp only [map_pow,map_add,add_pow_expChar_pow]

def co {n : ℕ} (h : n ≤ D.e) : k →+* D.Layer n where
  toFun a := D.tr n (D.lf a)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    rw [← map_add]
    exact ((D.same.mp ((D.lift_add x y).trans (map_add _ _ _).symm)).down h).eq
  map_mul' x y := by simp

abbrev C := D.co (le_refl D.e)

@[simp] theorem to_co (h : n ≤ D.e) (a : k) : D.tr n (D.lf a) = D.co h a := rfl

theorem co_ne (h : n ≤ D.e) (hn : 0 < n) {a : k} (ha : a ≠ 0) : D.co h a ≠ 0 := by
  intro eq
  apply ha
  simpa using (D.vanish.mp (show D.tr n (D.lf a) = 0 from eq)).red hn

end MSW.Place
