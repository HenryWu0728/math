module

public import MSW.RecoveryPoints

@[expose] public section
noncomputable section
namespace MSW.Recovery
open MvPolynomial

variable {a b c : ℕ} {A B C ω : ℂ}

theorem avoid_plane (d : Data a b c ω) (g : General a b c A B C)
    {x y z t : ℂ} (ha : Eqn a A x y z t) (hb : Eqn b B x y z t)
    (hc : Eqn c C x y z t) (nz : x≠0 ∨ y≠0 ∨ z≠0 ∨ t≠0) :
    x+2*y+3*z ≠ 0 := by
  by_cases ht : t=0
  · subst t
    have h : x≠0 ∨ y≠0 ∨ z≠0 := by simpa using nz
    have H (j : ℕ) (hj : 0<j) (D : ℂ) (he : Eqn j D x y z 0) :
        x^j+y^j+z^j=0 := by simpa [Eqn,zero_pow hj.ne'] using he
    rcases (d.zeros x y z h).mp ⟨H a d.ha A ha,H b (d.ha.trans d.ab) B hb,
      H c ((d.ha.trans d.ab).trans d.bc) C hc⟩ with ⟨_,p⟩|⟨_,p⟩
    · intro e
      rcases p with ⟨hx,hy⟩|⟨hy,hx⟩|⟨hz,hx⟩
      · have ez : z=0 := by linear_combination e - hx - 2*hy
        simp [ez] at hy
        simp [hx,hy,ez] at h
      · have ez : z=0 := by linear_combination (e - hx - 2*hy)/2
        simp [ez] at hx
        simp [hx,hy,ez] at h
      · have ey : y=0 := by linear_combination e - hx - 3*hz
        simp [ey] at hx
        simp [hx,ey,hz] at h
    · have e : ω^2+ω+1=0 := (mul_eq_zero.mp
        (show (ω-1)*(ω^2+ω+1)=0 by linear_combination d.hw)).resolve_left
          (sub_ne_zero.mpr d.nw)
      have e2 : ω^2 ≠ 1 := by
        intro hh
        exact d.nw (by linear_combination d.hw - ω*hh)
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have hn : z≠0 := by intro hz; simp [hz] at h
        convert mul_ne_zero hn (sub_ne_zero.mpr d.nw.symm) using 2
        linear_combination 2*z*e
      · have hn : z≠0 := by intro hz; simp [hz] at h
        convert mul_ne_zero hn (sub_ne_zero.mpr e2.symm) using 2
        linear_combination 2*z*e
  · have H (j : ℕ) (D : ℂ) (he : Eqn j D x y z t) :
        (x*t⁻¹)^j+(y*t⁻¹)^j+(z*t⁻¹)^j=D := by
      simpa [Eqn,mul_inv_cancel₀ ht] using he.scale t⁻¹
    have h := (g.simple _ _ _ (H a A ha) (H b B hb) (H c C hc)).1
    intro he
    exact h (by linear_combination t⁻¹*he)

theorem no_center (d : Data a b c ω) (g : General a b c A B C)
    (v : Fin 4 → ℂ) (ha : eval v (form a A) = 0) (hb : eval v (form b B) = 0)
    (hc : eval v (form c C) = 0) (h : eval v H = 0) : v=0 := by
  by_contra n
  have nz : v 0≠0 ∨ v 1≠0 ∨ v 2≠0 ∨ v 3≠0 := by
    by_contra! p
    apply n
    funext i
    fin_cases i <;> simp [p.1,p.2.1,p.2.2.1,p.2.2.2]
  exact avoid_plane d g (by simpa [form,Eqn,sub_eq_zero] using ha)
    (by simpa [form,Eqn,sub_eq_zero] using hb) (by simpa [form,Eqn,sub_eq_zero] using hc)
    nz (by simpa [H] using h)

end MSW.Recovery
