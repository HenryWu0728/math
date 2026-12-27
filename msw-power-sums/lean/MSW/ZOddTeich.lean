module

public import MSW.ZOddBase
public import MSW.ZSecant

@[expose] public section

/-! # Unramified lifting for two transverse odd indices of either sign -/

noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable [CharP k 2] [PerfectRing k 2]

theorem Unram.zpow {D : Place R k} {x : R} (h : D.Unram x) (j : ℤ) : D.Unram (x^j) := by
  rcases Int.natAbs_eq j with e|e
  · rw [e,zp_nat]; exact h.pow _
  rw [e,zp_neg_nat]
  suffices g : D.Unram (Ring.inverse x) from g.pow _
  by_cases u : IsUnit x
  · apply Unram.unit_div _ h ((D.un _).mpr u)
    rw [Ring.inverse_mul_cancel _ u]
    exact Teich.one.unram
  rw [Ring.inverse_non_unit _ u]
  exact Teich.zero.unram

private theorem zodd_approx (D : Place R k) {m e : ℤ} (hm : Odd m) (he : Odd e)
    {x y : R} (zm : ZS x y m = 0) (ze : ZS x y e = 0) (ne : D.rd x ^ m ≠ D.rd x ^ e)
    (n : ℕ) : ∃ u v, D.Unram u ∧ D.Unram v ∧ D.Lo (x-u) (n+1) ∧ D.Lo (y-v) (n+1) := by
  induction n with
  | zero =>
    exact ⟨_,_,D.unram_lift (D.rd x),D.unram_lift (D.rd y),D.small (by simp),D.small (by simp)⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,du,dv⟩ := ih
    have rx := du.red (by omega)
    have ry := dv.red (by omega)
    rw [map_sub,sub_eq_zero] at rx ry
    obtain ⟨a,b,c,d,ex,ey⟩ := D.zodd_solve hm he rx ry zm ze ne
    have low {j : ℤ} (z : ZS x y j = 0) : D.Lo (ZS u v j) (n+1) := by
      obtain ⟨a,r,_⟩ := D.zodd_secant rx j
      obtain ⟨b,s,_⟩ := D.zodd_secant ry j
      rw [show ZS u v j= -((x-u)*a+(y-v)*b) by unfold ZS at *; linear_combination z-r-s]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left du _) (dvd_mul_of_dvd_left dv _))
    have un (j : ℤ) : D.Unram (ZS u v j) :=
      (Teich.one.unram.add (hu.zpow j)).add (hv.zpow j)
    have step {x w a b : R} (hw : D.Unram w) (h : x-w=a*ZS u v m+b*ZS u v e) :
        ∃ z, D.Unram z ∧ D.Lo (x-z) (n+1+1) := by
      let A := D.lf (D.rd a)
      let B := D.lf (D.rd b)
      refine ⟨w+(A*ZS u v m+B*ZS u v e), hw.add
        (((D.unram_lift _).mul (un m)).add ((D.unram_lift _).mul (un e))),?_⟩
      rw [show x-(w+(A*ZS u v m+B*ZS u v e))=ZS u v m*(a-A)+ZS u v e*(b-B) by linear_combination h]
      exact ((low zm).mul (D.small (by simp [A]))).add ((low ze).mul (D.small (by simp [B])))
    obtain ⟨s,hs,ds⟩ := step hu ex
    obtain ⟨t,ht,dt⟩ := step hv ey
    exact ⟨s,t,hs,ht,ds,dt⟩

theorem zodd_unram (D : Place R k) {m e : ℤ} (hm : Odd m) (he : Odd e)
    {x y : R} (zm : ZS x y m = 0) (ze : ZS x y e = 0) (ne : D.rd x ^ m ≠ D.rd x ^ e) :
    D.Unram x ∧ D.Unram y := by
  have fix {u w : R} (n : ℕ) (hw : D.Unram w) (h : D.Lo (u-w) (D.e*n+1)) :
      ∃ z, D.Teich 0 z z ∧ (2:R)^n ∣ u-z := by
    obtain ⟨z,g,d⟩ := hw n
    exact ⟨z,g,by simpa using dvd_add ((D.at_two.pow n).dvd (h.down (Nat.le_succ _))) d⟩
  constructor <;> intro n
  · obtain ⟨u,v,hu,_,i,_⟩ := D.zodd_approx hm he zm ze ne (D.e*n)
    exact fix n hu i
  · obtain ⟨u,v,_,hv,_,j⟩ := D.zodd_approx hm he zm ze ne (D.e*n)
    exact fix n hv j

end MSW.Place
