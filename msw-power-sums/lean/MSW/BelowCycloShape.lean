module

public import MSW.BelowCycloDepth

@[expose] public section

/-! The three possible local lifting calculations at a cyclotomic residue. -/
noncomputable section
namespace MSW.Place.Cyclo

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

structure Shape (D : Place R k) (x y : R) (m n t : ℕ) : Prop where
  om : Odd m
  cx : D.rd x^3=1
  cy : D.rd y^3=1
  zm : S x y m = 0
  zn : S x y n = 0
  tp : 0<t
  et : D.Ex (x^m-D.lf (D.rd x^m)) t
  kind :
    (3*t = D.e ∧ D.rd x^n = D.rd x^m ∧ ∃ h : ℕ, Odd h ∧ n=m+4*h) ∨
    (3*t = D.e ∧ ∃ d : ℕ, Odd d ∧ n=2*d ∧ D.rd x^d = D.rd x^m) ∨
    (3*t = 2*D.e ∧ D.rd x^n ≠ D.rd x^m ∧ 4 ∣ n ∧ 0<n)

end MSW.Place.Cyclo
