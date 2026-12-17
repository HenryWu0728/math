module

public import CKW.Residue
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

noncomputable section
namespace CKW

open IsLocalRing IsDiscreteValuationRing

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero R] [IsAdicComplete (maximalIdeal R) R]
    [CharP (ResidueField R) 3] [PerfectRing (ResidueField R) 3]

omit [CharZero R] [IsAdicComplete (maximalIdeal R) R] [PerfectRing (ResidueField R) 3] in
local instance : CharP (R ⧸ maximalIdeal R) 3 :=
  inferInstanceAs (CharP (ResidueField R) 3)

def teich : ResidueField R →*₀ R :=
  (Perfection.teichmuller₀ 3 (maximalIdeal R)).comp
    (Perfection.lift 3 (ResidueField R) (ResidueField R) (RingHom.id _)).toMonoidWithZeroHom

omit [CharZero R] in
lemma teich_spec (a : ResidueField R) : residue R (teich R a) = a := by
  change Ideal.Quotient.mk (maximalIdeal R) (Perfection.teichmuller₀ 3 (maximalIdeal R) _) = a
  rw [Perfection.mk_teichmuller₀]
  rfl

theorem dvrPlace : ∃ D : Place R (ResidueField R), D.rd = residue R := by
  obtain ⟨p,hp⟩ := exists_irreducible R
  have ker (x : R) : residue R x = 0 ↔ p ∣ x := by
    rw [residue_eq_zero_iff, (irreducible_iff_uniformizer p).mp hp, Ideal.mem_span_singleton]
  have dec (x : R) (hx : x ≠ 0) : ∃ (t : ℕ) (u : R), residue R u ≠ 0 ∧ x = p^t*u := by
    obtain ⟨n,u,hu⟩ := (associated_pow_irreducible hx hp).imp (fun _ he ↦ he.symm)
    exact ⟨n,u,(residue_ne_zero_iff_isUnit _).mpr u.isUnit,hu.symm⟩
  obtain ⟨e,u,hu,he⟩ := dec 3 (by norm_num)
  have pos : 0 < e := by
    by_contra! h
    have h3 : residue R 3 = 0 := by
      rw [map_ofNat]
      simpa using CharP.cast_eq_zero (ResidueField R) 3
    rw [he, Nat.eq_zero_of_le_zero h, pow_zero, one_mul] at h3
    exact hu h3
  exact ⟨⟨p,hp.ne_zero,residue R,ker,residue_ne_zero_iff_isUnit,teich R,teich_spec R,dec,
    e,pos,u,hu,he⟩,rfl⟩
end CKW
