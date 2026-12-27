module

public import MSW.ZOddOrbit
public import MSW.ZBelowGaps

@[expose] public section

/-! # Uniqueness of the invariant tuple for three odd indices of mixed signs -/
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]

theorem zodd_values {a b c : ℕ} (ha : 0<a) (hb : 0<b) (bc : b<c)
    (cop : (a.gcd b).gcd c=1) (oa : Odd a) (ob : Odd b) (oc : Odd c)
    {F : Type*} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (x y X Y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (hX : D.rd X ≠ 0) (hY : D.rd Y ≠ 0)
    (p : SignedExceptional a b c (f x) (f y)) (q : SignedExceptional a b c (f X) (f Y)) :
    values (c-b) (f x) (f y) = values (c-b) (f X) (f Y) := by
  refine D.zodd_orbit ob oc oa f hf ?_ x y X Y hx hy hX hY p q
  intro u v hu hv P
  have za := D.zodd_unmap_neg f hf hu hv P.za
  have zb : ZS u v (b:ℤ)=0 := by simpa only [S,ZS,zp_nat] using odd_unmap f hf P.zb
  have zc : ZS u v (c:ℤ)=0 := by simpa only [S,ZS,zp_nat] using odd_unmap f hf P.zc
  have la : Odd (-(a:ℤ)) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at oa; omega
  have lb : Odd (b:ℤ) := by exact_mod_cast ob
  have lc : Odd (c:ℤ) := by exact_mod_cast oc
  have ab : -(a:ℤ)<b := by omega
  have bc' : (b:ℤ)<c := by omega
  have gc : ((-(a:ℤ)).natAbs.gcd (b:ℤ).natAbs).gcd (c:ℤ).natAbs=1 := by simpa using cop
  have no_tor (n : ℕ) (hn : 0<n) (e : u^n=1) (g : v^n=1) : False :=
    P.nt ⟨n,hn,by rw [←map_pow,e,map_one],by rw [←map_pow,g,map_one]⟩
  have ne : ¬ (D.rd u ^ (-(a:ℤ)) = D.rd u ^ (b:ℤ) ∧ D.rd u ^ (b:ℤ) = D.rd u ^ (c:ℤ)) := by
    rintro ⟨i,j⟩
    obtain ⟨n,hn,e,g⟩ := D.zodd_repeat la lb lc ab bc' u v hu hv za zb zc i j
    exact no_tor n hn e g
  obtain ⟨du,dv⟩ := D.zodd_integral la lb lc ab bc' u v hu hv za zb zc
  rcases D.zodd_digits la lb lc ab bc' gc u v hu hv za zb zc du dv ne with
    ⟨su,sv⟩ | ⟨tu,tv⟩
  · refine ⟨su,sv,?_⟩
    rintro ⟨i,j⟩
    apply ne
    rw [zpow_natCast,zpow_natCast]
    exact ⟨(i.trans j).symm,i⟩
  · exact (no_tor 3 (by decide) tu tv).elim

end MSW.Place
