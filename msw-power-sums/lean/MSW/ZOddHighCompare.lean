module

public import MSW.ZOddHighPowers

@[expose] public section

/-! The two signs in the switched odd differences are incompatible. -/
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k)

private theorem zhigh_solve {A B P Q x y : R}
    (h : D.rd A+D.rd B=1) (g : D.rd P+D.rd Q=1) (ne : D.rd A ≠ D.rd P)
    (f : (4:R) ∣ A*x+B*y) (t : (4:R) ∣ P*x+Q*y) : (4:R) ∣ x := by
  have u : IsUnit (A*Q-B*P) := by
    apply (D.un _).mp
    rw [map_sub,map_mul,map_mul]
    intro e
    apply ne
    linear_combination e + D.rd P*h - D.rd A*g
  apply u.dvd_mul_left.mp
  rw [show (A*Q-B*P)*x = Q*(A*x+B*y)-B*(P*x+Q*y) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right f _) (dvd_mul_of_dvd_right t _)

omit [IsDomain R] in
private theorem zhigh_comb {P Q x y u v : R} (m : ℤ) (z : (4:R) ∣ P*x+Q*y)
    (w : (4:R) ∣ P*u+Q*v) :
    (4:R) ∣ P*(m*x-u)+Q*(m*y-v) ∧ (4:R) ∣ P*(m*x+u)+Q*(m*y+v) := by
  obtain ⟨i,ei⟩ := z
  obtain ⟨j,ej⟩ := w
  exact ⟨⟨m*i-j,by linear_combination (m:R)*ei-ej⟩,⟨m*i+j,by linear_combination (m:R)*ei+ej⟩⟩

private theorem zhigh_weighted {u v U V A B w z r s c : R} {m n : ℤ}
    (cn : c ≠ 0) (h : ZPwr A B u v n = 0) (g : 4*c ∣ ZPwr A B U V m)
    (x : U^m-u^n=c*(w+4*r)) (y : V^m-v^n=c*(z+4*s)) :
    (4:R) ∣ A*w+B*z := by
  obtain ⟨i,e⟩ := g
  unfold ZPwr at h e
  refine ⟨i-(A*r+B*s),?_⟩
  apply mul_left_cancel₀ cn
  linear_combination e-h-A*x-B*y

variable [CharP k 2] [CharZero R]

theorem zhigh_compare {u v U V L M : R} {a b e d r s : k} {m j n t q : ℤ}
    (rt : t ≠ 0) (rq : q ≠ 0)
    (hj : j=m+2*t) (hn : n=2*q) (ht : Even t) (hq : Even q)
    (ex : u=1+2*L) (ey : v=1+2*M)
    (ru : D.rd u=1) (rv : D.rd v=1)
    (hU : 4*(t:R) ∣ U-u) (hV : 4*(t:R) ∣ V-v)
    (zm : ZPwr (D.lf a) (D.lf b) u v m = 0)
    (zj : ZPwr (D.lf e) (D.lf d) u v j = 0)
    (zn : ZPwr (D.lf r) (D.lf s) u v n = 0)
    (wm : 4*(4*(t:R)) ∣ ZPwr (D.lf e) (D.lf d) U V m)
    (wj : 4*(4*(t:R)) ∣ ZPwr (D.lf a) (D.lf b) U V j)
    (wn : 4*(4*(t:R)*n) ∣ ZPwr (D.lf r) (D.lf s) U V n)
    (ab : a+b=1) (ed : e+d=1) (rs : r+s=1) (cy : 1+r*s=0)
    (ar : a ≠ r) (er : e ≠ r) : H (D.rd L)=0 := by
  obtain ⟨w,i,j₁,k,xn,xm,xj⟩ := D.zhigh_powers ex ht hq ru hU hj hn
  obtain ⟨z,i',j₁',k',yn,ym,yj⟩ := D.zhigh_powers ey ht hq rv hV hj hn
  have tn : 4*(t:R) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr rt)
  have nn : (n:R) ≠ 0 := Int.cast_ne_zero.mpr (by rw [hn]; exact mul_ne_zero (by decide) rq)
  have hz := zhigh_weighted (mul_ne_zero tn nn) zn wn xn yn
  have hw := D.zhigh_even_relation ex ey hq rq (by rw [←hn]; exact zn) (D.odd_cube rs cy).2.2
  obtain ⟨l₁,l₂⟩ := zhigh_comb m hz hw
  have s₁ := zhigh_weighted tn zj wm xm ym
  have s₂ := zhigh_weighted tn zm wj xj yj
  rw [←mul_assoc,←mul_assoc (D.lf d)] at s₁
  rw [←mul_assoc,←mul_assoc (D.lf b)] at s₂
  have v₁ := D.zhigh_solve (by simpa [D.rd_zp,ru,rv] using ed) (by simpa using rs)
    (by simpa [D.rd_zp,ru] using er) s₁ l₁
  have v₂ := D.zhigh_solve (by simpa [D.rd_zp,ru,rv] using ab) (by simpa using rs)
    (by simpa [D.rd_zp,ru] using ar) s₂ l₂
  obtain ⟨u',du⟩ := v₁
  obtain ⟨v',dv⟩ := v₂
  have eq : highZ L = 2*(v'-u') := by
    apply mul_left_cancel₀ D.at_two.ne
    linear_combination dv-du
  have f := congrArg D.rd eq
  simpa [highZ,H,map_ofNat,CharTwo.two_eq_zero] using f

end MSW.Place
