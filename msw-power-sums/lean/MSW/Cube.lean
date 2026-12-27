module

public import MSW.CubeChart

@[expose] public section
noncomputable section

namespace MSW

/-- Local contribution and exact order of the homogenizing variable
at either cube-root point. For general coefficients the only possible
cancellation at the threshold 2a=b is excluded by `hg`. -/
theorem cube_chart {a b c : ℕ} {A B C ω : ℂ} {R : Type} [CommRing R] [Algebra ℂ R]
    {x y t : R} (ha : 0<a) (hab : a<b) (hbc : b<c) (h3 : ¬ 3 ∣ a*b*c)
    (hw : ω^3=1) (hn : ω≠1) (hA : A≠0) (hB : B≠0)
    (hg : 2*a=b → B / (b:ℂ) ≠ ((b:ℂ)-c) / 6 * (A / (a:ℂ))^2)
    (p : Chart a b c A B C ω (ω^2) x y t) (f : R →ₐ[ℂ] ℂ)
    (h : ∀ z, f z ≠ 0 → IsUnit z) (fx : f x = ω) (fy : f y = ω^2) (ft : f t = 0) :
    Module.finrank ℂ R = mu a b c ∧ (∀ k : ℕ, t^k = 0 ↔ cubeIndex a b c ≤ k) := by
  have ha3 : a%3≠0 := fun e => h3 (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero e) _) _)
  have hb3 : b%3≠0 := fun e => h3 (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) _) _)
  have hc3 : c%3≠0 := fun e => h3 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) _)
  have hb := ha.trans hab
  have hc := hb.trans hbc
  by_cases e : b%3=c%3
  · by_cases e' : a%3=b%3
    · simpa only [mu,cubeIndex,ite_eq_right h3,ite_eq_left (And.intro e' e)] using
        Cube.uniform p ha hab hbc hw hn ha3 e' e hA h fx fy ft
    · simpa only [mu,cubeIndex,ite_eq_right h3,ite_eq_right (show ¬(a%3=b%3 ∧ b%3=c%3) from
        fun y => e' y.1),ite_eq_left e] using
        Cube.two_residues (Cube.rotate p) hb hbc ha hw hn hb3 ha3 e (Ne.symm e') hB (fun _ => hA)
          hg h fx fy ft
  · have ne : ¬(a%3=b%3 ∧ b%3=c%3) := fun y => e y.2
    simp only [mu,cubeIndex,ite_eq_right h3,ite_eq_right ne,ite_eq_right e]
    by_cases e' : a%3=b%3
    · simpa only [min_eq_left (by omega : a ≤ 2*c)] using
        Cube.two_residues p ha hab hc hw hn ha3 hc3 e' (by omega) hA
          (by intro; omega) (by intro; omega) h fx fy ft
    · simpa only [min_eq_left (by omega : a ≤ 2*b)] using
        Cube.two_residues (Cube.swap_last p) ha (hab.trans hbc) hb hw hn ha3 hb3 (by omega)
          e' hA (fun _ => hB) (by intro; omega) h fx fy ft

end MSW
