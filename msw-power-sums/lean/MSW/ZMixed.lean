module
public import MSW.ZMixedIntegral
public import MSW.ZDoubleBase
public import MSW.ZOdd
public import MSW.ZCyclo

@[expose] public section
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]

theorem zmixed_residue {a b c : ℤ} {x y : R}
    (ap : a≠0) (bp : b≠0) (cp : c≠0) (ab : a<b) (bc : b<c)
    (cop : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (ev : ¬(Odd a ∧ Odd b ∧ Odd c))
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : ZS x y a=0) (zb : ZS x y b=0) (zc : ZS x y c=0)
    (nt : ¬∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1) : D.rd x^3=1 ∧ D.rd y^3=1 := by
  have ac := ab.trans bc
  have oa : Odd a ∨ Odd b ∨ Odd c := by
    by_contra! h
    have dv {j : ℤ} (e : Even j) : 2 ∣ j.natAbs := by
      rw [Int.even_iff] at e; omega
    have h2 := Nat.dvd_gcd (Nat.dvd_gcd (dv h.1) (dv h.2.1)) (dv h.2.2)
    omega
  by_cases ux : (2:R) ∣ x-D.lf (D.rd x)
  · have uy : (2:R) ∣ y-D.lf (D.rd y) := by
      apply D.at_two.dvd
      rcases oa with ha|hb|hc
      · exact D.zdepth_move ha hy za le_rfl (Double.modTwo D ux)
      · exact D.zdepth_move hb hy zb le_rfl (Double.modTwo D ux)
      · exact D.zdepth_move hc hy zc le_rfl (Double.modTwo D ux)
    exact (D.zintegral_cyclo ap bp cp ab bc cop ev x y hx hy za zb zc ux uy).resolve_left nt
  obtain ⟨t,ht,te,et,ey⟩ : ∃ t, 0<t ∧ t<D.e ∧
      D.Ex (x-D.lf (D.rd x)) t ∧ D.Ex (y-D.lf (D.rd y)) t := by
    rcases oa with ha|hb|hc
    · exact D.zlow_pair ha hx hy za ux
    · exact D.zlow_pair hb hx hy zb ux
    · exact D.zlow_pair hc hx hy zc ux
  have finish {u v w : ℤ} (gc : (u.natAbs.gcd v.natAbs).gcd w.natAbs=1)
      (p : (D.rd x^u)^3=1 ∧ (D.rd y^u)^3=1 ∧ (D.rd x^v)^3=1 ∧
        (D.rd y^v)^3=1 ∧ (D.rd x^w)^3=1 ∧ (D.rd y^w)^3=1) :
      D.rd x^3=1 ∧ D.rd y^3=1 := by
    obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩ := p
    have f {z : k} (h : (z^u)^3=1) (g : (z^v)^3=1) (j : (z^w)^3=1) : z^3=1 := by
      rw [←pow_one (z^3),←gc,pow_gcd_eq_one,pow_gcd_eq_one]
      exact ⟨⟨zabs_pow_one (by rw [←zfield_comm,h]),zabs_pow_one (by rw [←zfield_comm,g])⟩,
        zabs_pow_one (by rw [←zfield_comm,j])⟩
    exact ⟨f a₁ b₁ c₁,f a₂ b₂ c₂⟩
  have acb : (a.natAbs.gcd c.natAbs).gcd b.natAbs=1 := by rw [Nat.gcd_assoc,Nat.gcd_comm c.natAbs b.natAbs,←Nat.gcd_assoc,cop]
  have bac : (b.natAbs.gcd a.natAbs).gcd c.natAbs=1 := by rw [Nat.gcd_comm b.natAbs a.natAbs,cop]
  have bca : (b.natAbs.gcd c.natAbs).gcd a.natAbs=1 := by rw [Nat.gcd_comm,←Nat.gcd_assoc,cop]
  have cab : (c.natAbs.gcd a.natAbs).gcd b.natAbs=1 := by rw [Nat.gcd_comm c.natAbs a.natAbs,acb]
  rcases Int.even_or_odd a with ha|ha <;> rcases Int.even_or_odd b with hb|hb <;>
    rcases Int.even_or_odd c with hc|hc
  · simp [Int.not_odd_iff_even.mpr ha,Int.not_odd_iff_even.mpr hb,Int.not_odd_iff_even.mpr hc] at oa
  · exact finish cab ((D.ztwo_even_base hc ha hb ap bp ab.ne x y hx hy zc za zb ht et ey).resolve_left nt)
  · exact finish bac ((D.ztwo_even_base hb ha hc ap cp ac.ne x y hx hy zb za zc ht et ey).resolve_left nt)
  · exact finish bca (D.zodd_base hb hc bc ha ap hx hy zb zc za ht te et ey)
  · exact finish cop ((D.ztwo_even_base ha hb hc bp cp bc.ne x y hx hy za zb zc ht et ey).resolve_left nt)
  · exact finish acb (D.zodd_base ha hc ac hb bp hx hy za zc zb ht te et ey)
  · exact finish cop (D.zodd_base ha hb ab hc cp hx hy za zb zc ht te et ey)
  · exact (ev ⟨ha,hb,hc⟩).elim

end MSW.Place
