module

public import MSW.DoubleF

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {A B L M U V z z' T Z P x y : R} {a b r s w : k} {i m t : ℕ}

omit [CharP k 2] [PerfectRing k 2] in
lemma halfData (hm : Odd m) (zm : S x y m=0) (lv : Level D x y T Z m i L M)
    (ea : a=(D.rd x^m)^(2^i)) (eb : b=(D.rd y^m)^(2^i)) :
    ∃ P, D.rd P=a*b ∧
      (4:R) ∣ P^2 - D.lf (a*b)^2*(1+2*(L+M)) ∧
      (4:R) ∣ 1 - D.lf a^2 - D.lf b^2 - 2*(P+D.lf a^2*L+D.lf b^2*M) := by
  let X := (x^m)^(2^i)
  let Y := (y^m)^(2^i)
  have hx : X^2=D.lf a^2*(1+2*L)^m := by
    unfold X
    rw [← pow_mul,← pow_succ,pow_right_comm,lv.left,mul_pow,← map_pow D.lf,
      pow_right_comm (D.rd x),pow_succ 2 i,pow_mul _ (2^i),←ea,map_pow]
  have hy : Y^2=D.lf b^2*(1+2*M)^m := by
    unfold Y
    rw [← pow_mul,← pow_succ,pow_right_comm,lv.right,mul_pow,← map_pow D.lf,
      pow_right_comm (D.rd y),pow_succ 2 i,pow_mul _ (2^i),←eb,map_pow]
  have he : (2:R) ∣ 1+X+Y := by
    apply D.at_two.dvd
    apply D.vanish.mp
    have h := congrArg (D.tr D.e) (congrArg (fun r:R => r^(2^i)) zm)
    simpa only [S,X,Y,map_add,map_one,map_pow,add_pow_expChar_pow,one_pow,
      zero_pow (by positivity : 2^i≠(0:ℕ)),map_zero] using h
  obtain ⟨v,hv⟩ := he
  obtain ⟨u,hu⟩ := odd_principal_pow hm L
  obtain ⟨p,hp⟩ := odd_principal_pow hm M
  rw [hu] at hx
  rw [hp] at hy
  refine ⟨X*Y,by simp only [X,Y,map_mul,map_pow,ea,eb],?_,?_⟩
  · rw [mul_pow,hx,hy,map_mul]
    refine ⟨(D.lf a*D.lf b)^2*(L*M+u+p+2*L*p+2*M*u+4*u*p),?_⟩
    ring
  · refine ⟨v-v^2+D.lf a^2*u+D.lf b^2*p,?_⟩
    linear_combination hx+hy+(1-X-Y-2*v)*hv

lemma refG (f : Jet D L U z) (g : Jet D M V z')
    (rp : D.rd P=a*b)
    (h : (4:R) ∣ 1-D.lf a^2-D.lf b^2-2*(P+D.lf a^2*L+D.lf b^2*M)) :
    ∃ r, P=D.lf (a*b)-D.lf a^2*(L-U)-D.lf b^2*(M-V)+2*r := by
  obtain ⟨j,hj⟩ := h
  let v := P+D.lf a^2*(L-U)+D.lf b^2*(M-V)+2*j
  have hv : D.Unram v := by
    apply Unram.half
    have he : 2*v=1-D.lf a^2-D.lf b^2-2*(D.lf a^2*U+D.lf b^2*V) := by
      unfold v
      linear_combination -hj
    rw [he]
    have ua := (D.unram_lift a).pow 2
    have ub := (D.unram_lift b).pow 2
    exact ((Teich.one.unram.sub ua).sub ub).sub
      (Teich.two.unram.mul ((ua.mul f.un).add (ub.mul g.un)))
  have rv : D.rd v=a*b := by simp [v,rp,f.res,g.res,map_ofNat,CharTwo.two_eq_zero]
  obtain ⟨r,hr⟩ := hv.two
  rw [rv] at hr
  unfold v at hr
  exact ⟨r-j,by linear_combination hr⟩

lemma repeatedG (f : Jet D L U z) (g : Jet D M V z') (hs : s≠0) (hw : s*w=r)
    (row : D.Lo (D.lf r * delta D L+D.lf s * delta D M) D.e)
    (hxy : (2:R) ∣ (L-U)*(M-V))
    (rp : D.rd P=a*b)
    (h₁ : (4:R) ∣ P^2-D.lf (a*b)^2*(1+2*(L+M)))
    (h₂ : (4:R) ∣ 1-D.lf a^2-D.lf b^2-2*(P+D.lf a^2*L+D.lf b^2*M)) :
    D.C ((a^2+b^2*w)^2)*D.tr D.e z +
      D.C ((a*b)*(a^2+b^2*w)+(a*b)^2*(1+w))*D.tr D.e (L-U) =
        D.C ((a*b)^2*(D.rd L+D.rd M)) := by
  obtain ⟨u,hu⟩ := refG D f g rp h₂
  let A := D.lf a^2
  let B := D.lf b^2
  let C := D.lf (a*b)
  obtain ⟨q,hq⟩ := hxy
  obtain ⟨v,hv⟩ := h₁
  have e : D.tr D.e (A^2*z+B^2*z'-C*(A*(L-U)+B*(M-V))-C^2*(L+M))=0 := by
    apply cancelFour
    refine ⟨v-u*(C-A*(L-U)-B*(M-V)+u)-A*B*q,?_⟩
    rw [hu] at hv
    unfold A B C
    linear_combination hv - (D.lf a^2)^2*f.sq - (D.lf b^2)^2*g.sq - 2*(D.lf a^2)*(D.lf b^2)*hq
  obtain ⟨hmv,hz⟩ := f.compare D g hs hw row
  unfold A B C at e
  rw [map_sub,map_sub,sub_eq_zero,CharTwo.sub_eq_add] at e
  simp only [map_add,map_mul,map_pow,D.to_co le_rfl] at e
  rw [hz,hmv,f.expand D,g.expand D,hmv] at e
  simp only [map_add,map_mul,map_pow,map_one,add_sq,CharTwo.two_eq_zero,zero_mul,add_zero] at e ⊢
  linear_combination e + CharTwo.two_eq_zero (R:=D.Layer D.e) *
    ((D.co (le_refl D.e) a*D.co (le_refl D.e) b)^2*(1+D.co (le_refl D.e) w)*D.tr D.e (L-U))

end MSW.Place.Double
