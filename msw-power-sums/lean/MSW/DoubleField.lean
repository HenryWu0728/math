module

public import MSW.OddBase

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {k : Type*} [Field k] [CharP k 2] {a b r s l m c w : k}

private theorem variance {u v : k} (rs : r+s=1) :
    r*u^2+s*v^2=(r*u+s*v)^2+r*s*(u+v)^2 := by grind

private theorem lin_reduce {z f : k} (hr : r≠0) (hs : s≠0)
    (h : f^2=1+r*s) (g : f=f^2+r*s*z^2) :
    (1+f)*z^2=f := by
  have h1 : 1+f ≠ 0 := by
    intro e
    have eq : r*s=0 := by grind
    -- When the weights differ from zero the carry cannot be one.
    grind
  apply mul_left_cancel₀ h1
  have e : (1+f)^2=r*s := by grind
  rw [← mul_assoc,← pow_two,e]; grind

theorem field_reduce (ab : a+b=1) (rs : r+s=1) (_ha : a≠0) (_hb : b≠0)
    (hr : r≠0) (hs : s≠0) (nc : 1+r*s≠0) (ax : l*a^2=m*b^2)
    (line : (r*l+s*m)^2=1+r*s) (rep : r*H l+s*H m=0) :
    r=a^8 ∧ s=b^8 ∧ (a^4*l+b^4*m)^2=1+a^4*b^4 := by
  let f := r*l+s*m
  let z := l+m
  have f2 : f^2=1+r*s := line
  have fn : f≠0 := fun e ↦ nc (by rw [←f2,e]; simp)
  have g : f=r*l^2+s*m^2 := by unfold H at rep; unfold f; grind
  have rz := lin_reduce hr hs f2 (g.trans (variance rs))
  have ab2 : a^2+b^2=1 := by grind
  have eq : m=a^2*z := by unfold z; grind
  have h : f=(r+a^4)*z^2 := by
    rw [g]
    have l' : l=z+m := by unfold z; grind
    rw [l',eq]
    generalize z = z₀
    clear * - rs
    grind
  have nz : z^2≠0 := fun e ↦ fn (by rw [h,e,mul_zero])
  have fw : 1+f=r+a^4 := mul_right_cancel₀ nz (rz.trans h)
  have ra : r=a^8 := by
    generalize f = f₀ at f2 fw
    clear * - f2 fw rs
    grind
  have sb : s=b^8 := by
    clear * - rs ab ra
    grind
  refine ⟨ra,sb,?_⟩
  have ff : f=1+a^4*b^4 := by
    generalize f = f₀ at fw ⊢
    clear * - fw ra ab
    grind
  rw [add_sq,show (2:k)=0 from CharTwo.two_eq_zero,zero_mul,zero_mul,add_zero,
    mul_pow,mul_pow,← pow_mul,← pow_mul b]
  rw [← ra,← sb,← g,ff]


private theorem weight {d f z : k} (df : 1+f=d^4)
    (fz : d^4*z^2=f) (hd : d≠0) :
    d^4*(z+z^2)=d^2*z := by
  have e : (d^2*z-(1+d^2))^2=0 := by grind
  have h := sub_eq_zero.mp (eq_zero_of_pow_eq_zero e)
  grind

omit [CharP k 2] in
private theorem combine {E F R G d z j : k} (ne : E≠0) (hd : d ≠ 0) (nz : z ≠ 0)
    (g : d^4*(z+z^2)=d^2*z) (h : d^4*z^2=j)
    (v : E*(d^2*z) = G*(c*j)) (u : E*F=G*(R*(z+z^2)))
    (cc : c=0 ∨ c=1) : F*d^4=R := by
  rcases cc with rfl|rfl
  · rw [zero_mul,mul_zero] at v
    exact (mul_ne_zero ne (mul_ne_zero (pow_ne_zero 2 hd) nz) v).elim
  have h' : (d^2*z)^2=j := by rw [mul_pow,← pow_mul]; exact h
  rw [one_mul,← h',sq (d^2*z)] at v
  have ve : E=G*(d^2*z) := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hd) nz)
    (v.trans (mul_assoc _ _ _).symm)
  apply mul_left_cancel₀ ne
  calc
    _ = (E*F)*d^4 := by ring
    _ = G*(d^4*(z+z^2))*R := by rw [u]; ring
    _ = E*R := by rw [g,← ve]

private theorem last_step {F d : k} (ab : a+b=1) (rs : r+s=1) (ra : r=a^8)
    (wc : s*w=r) (dd : d=a*b) (hd : d≠0) (nc : 1+r*s≠0)
    (f : F=d*(a^2+b^2*w)+d^2*(1+w)) (h : F*d^4=r) : False := by
  have eq : F*s=d*(a+r) := by
    clear * - ab rs wc dd f
    grind
  have p : r*s=d^8 := by
    clear * - ab rs ra dd
    grind
  have dr : d^3=a+r := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hd)
    calc
      _ = r*s := by rw [p]; ring
      _ = F*s*d^4 := by rw [← h]; ring
      _ = _ := by rw [eq]; ring
  have e : d*(1+d)^3=0 := by
    clear * - dd ab ra dr
    grind
  have z := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left hd)
  rw [p] at nc
  exact nc (by grind)

theorem field_finish (ab : a+b=1) (rs : r+s=1) (ha : a≠0) (hb : b≠0) (hr : r≠0)
    (hs : s≠0) (nc : 1+r*s≠0) (wc : s*w=r) (cc : c=0 ∨ c=1) (ax : l*a^2=m*b^2)
    (line : (r*l+s*m)^2=1+r*s) (rep : r*H l + s*H m=0)
    (valEq : (r+s*w^2)*((a*b)^2*(l+m))=(a^2+b^2*w)^2 * (c*(r*(H l)^2+s*(H m)^2)))
    (derEq : (r+s*w^2)*((a*b)*(a^2+b^2*w)+(a*b)^2*(1+w)) =
      (a^2+b^2*w)^2 * (r*(H l + H m))) : False := by
  obtain ⟨ra,sb,g⟩ := field_reduce ab rs ha hb hr hs nc ax line rep
  have ne : r+s*w^2≠0 := by
    clear * - rs wc hr
    grind
  let f := r*l+s*m
  have ff : f=1+(a*b)^4 := by
    unfold f
    rw [add_sq,show (2:k)=0 from CharTwo.two_eq_zero,zero_mul,zero_mul,add_zero,
      mul_pow,mul_pow,← pow_mul,← pow_mul b] at g
    rw [←ra,←sb] at g
    rw [mul_pow]
    clear * - rep g
    unfold H at rep
    grind
  have hd := mul_ne_zero ha hb
  have f2 : f^2=1+r*s := line
  have h : f=r*l^2+s*m^2 := by
    unfold f; clear * - rep; unfold H at rep; grind
  have df : 1+f=(a*b)^4 := by rw [ff]; grind
  have z := lin_reduce hr hs f2 (h.trans (variance rs))
  rw [df] at z
  have nz : l+m≠0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0),mul_zero] at z
    exact nc (by rw [← f2,← z]; simp)
  have wgt := weight df z hd
  have hsum : H l + H m = (l+m)+(l+m)^2 := by
    unfold H; rw [add_sq,show (2:k)=0 from CharTwo.two_eq_zero]; ring
  have j : r*H l^2+s*H m^2=f := by
    rw [variance rs,rep,hsum,zero_pow (by decide : 2≠0),zero_add,
      show r*s=((a*b)^4)^2 by rw [← pow_mul,mul_pow,←ra,←sb],
      ← mul_pow,wgt,mul_pow,← pow_mul]
    exact z
  rw [j] at valEq
  rw [hsum] at derEq
  exact last_step ab rs ra wc rfl hd nc rfl (combine ne hd nz wgt z valEq derEq cc)

end MSW.Place.Double
