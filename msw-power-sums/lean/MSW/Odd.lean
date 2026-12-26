module

public import MSW.OddOrbit
public import MSW.Below

@[expose] public section

/-! Uniqueness of the normalized exceptional triple at odd indices. -/
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]

theorem odd_values {a b c : ℕ} (deg : CKW.Degrees a b c)
    (ha : Odd a) (hb : Odd b) (hc : Odd c)
    {F : Type*} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (x y X Y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (hX : D.rd X ≠ 0) (hY : D.rd Y ≠ 0)
    (p : Exceptional a b c (f x) (f y)) (q : Exceptional a b c (f X) (f Y)) :
    values (b-a) (f x) (f y) = values (b-a) (f X) (f Y) := by
  refine D.odd_orbit ha hb hc f hf ?_ x y X Y hx hy hX hY p q
  intro u v hu hv P
  have za := odd_unmap f hf P.za
  have zb := odd_unmap f hf P.zb
  have zc := odd_unmap f hf P.zc
  have no_tor (n : ℕ) (hn : 0<n) (e : u^n=1) (g : v^n=1) : False :=
    P.nt ⟨n,hn,by rw [←map_pow,e,map_one],by rw [←map_pow,g,map_one]⟩
  have ne : ¬ (D.rd u ^ a = D.rd u ^ b ∧ D.rd u ^ b = D.rd u ^ c) := by
    rintro ⟨i,j⟩
    obtain ⟨n,hn,e,g⟩ := D.odd_repeat ha hb hc deg.ab deg.bc u v hu hv za zb zc i j
    exact no_tor n hn e g
  obtain ⟨du,dv⟩ := D.odd_integral ha hb hc deg.ab deg.bc u v hu hv za zb zc
  rcases D.odd_digits ha hb hc deg.ab deg.bc deg.gcd u v hu hv za zb zc du dv ne with
    ⟨su,sv⟩ | ⟨tu,tv⟩
  · exact ⟨su,sv,ne⟩
  · exact (no_tor 3 (by decide) tu tv).elim

end MSW.Place
