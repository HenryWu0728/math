module

public import MSW.Mixed

@[expose] public section
noncomputable section
namespace MSW

/-- A common zero of indices -a, b, c, normalized by its last coordinate. -/
structure SignedExceptional (a b c : ℕ) {F : Type*} [Field F] (x y : F) : Prop where
  hx : x ≠ 0
  hy : y ≠ 0
  za : S x⁻¹ y⁻¹ a = 0
  zb : S x y b = 0
  zc : S x y c = 0
  nt : ¬ Torsion x y

/-- Uniqueness of the symmetric invariants over a place of residue characteristic two. -/
def SignedLocalUniqueness (a b c : ℕ) : Prop :=
  ∀ {R k : Type} [CommRing R] [IsDomain R] [Field k] (D : Place R k)
    [CharP k 2] [PerfectRing k 2] [CharZero R] {F : Type} [Field F] (f : R →+* F),
    Function.Injective f → ∀ x y X Y : R,
    D.rd x ≠ 0 → D.rd y ≠ 0 → D.rd X ≠ 0 → D.rd Y ≠ 0 →
    SignedExceptional a b c (f x) (f y) → SignedExceptional a b c (f X) (f Y) →
    values (c-b) (f x) (f y) = values (c-b) (f X) (f Y)

end MSW
