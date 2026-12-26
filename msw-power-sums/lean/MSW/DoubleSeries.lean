module

public import MSW.DoubleExpansion
public import MSW.Low

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T : R} {m d t : ℕ}

lemma principal (hm : Odd m) (hx : D.rd x ≠ 0) (et : D.Ex T t)
    (ex : D.Ex (x-D.lf (D.rd x)) t)
    (em : D.tr D.e (x^m-D.lf (D.rd x^m)) = D.tr D.e T) :
    ∃ u, Linear u (D.tr D.e T) (D.C ((D.rd x^m)⁻¹)) ∧
      ∀ j : ℕ, D.tr D.e (x^j) = D.C (D.rd x^j)*u^j := by
  let a := D.rd x
  let u := D.C (a⁻¹)*D.tr D.e x
  have h (j : ℕ) : D.tr D.e (x^j) = D.C (a^j)*u^j := by
    unfold u
    rw [map_pow,mul_pow,← mul_assoc,← map_pow D.C,← map_mul,← mul_pow,
      mul_inv_cancel₀ hx,one_pow,map_one,one_mul]
  refine ⟨u,linear hm ?_ ?_,h⟩
  · have hv : u-1 = D.C (a⁻¹)*D.tr D.e (x-D.lf a) := by
      unfold u
      rw [map_sub,mul_sub,D.to_co le_rfl,← map_mul,inv_mul_cancel₀ hx,map_one]
    rw [hv]
    exact dvd_mul_of_dvd_right (map_dvd _ (et.dvd ex.lo)) _
  · rw [← em,map_sub,D.to_co le_rfl,h,mul_sub,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (pow_ne_zero m hx),map_one,one_mul]
    ring

def E (x y : R) (d : ℕ) := x^d+y^d+x^d*y^d

structure LocalData (T : D.Layer D.e) (A B U V : k) (X Y : D.Layer D.e) (m d : ℕ) : Prop where
  ab : A+B=1
  uv : U+V=1
  ha : A ≠ 0
  hb : B ≠ 0
  data : ∃ u v, Linear u T (D.C (A⁻¹)) ∧ Linear v T (D.C (B⁻¹)) ∧
    X = D.C U * u^d ∧ Y = D.C V * v^d ∧ 1 + D.C A*u^m+D.C B*v^m = 0

lemma localData (hm : Odd m) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (ex : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (zm : S x y m = 0) (rd : D.rd x^d+D.rd y^d=1) :
    LocalData D (D.tr D.e (x^m-D.lf (D.rd x^m))) (D.rd x^m) (D.rd y^m) (D.rd x^d)
      (D.rd y^d) (D.tr D.e (x^d)) (D.tr D.e (y^d)) m d := by
  have et := D.odd_ex hm hx ex
  obtain ⟨u,hu,eu⟩ := principal D hm hx et ex rfl
  have e : 1 + D.tr D.e (x^m)+D.tr D.e (y^m) = 0 := by
    simpa only [S,map_add,map_one,map_zero] using congrArg (D.tr D.e) zm
  have r := D.odd_sum zm
  have eq : D.tr D.e (y^m-D.lf (D.rd y^m)) = D.tr D.e (x^m-D.lf (D.rd x^m)) := by
    have h : D.C (D.rd x^m) + D.C (D.rd y^m) = 1 := by rw [← map_add,r,map_one]
    rw [map_sub,map_sub,D.to_co le_rfl,D.to_co le_rfl]
    change D.tr D.e (y^m) - D.C (D.rd y^m) = D.tr D.e (x^m)-D.C (D.rd x^m)
    grind
  obtain ⟨v,hv,ev⟩ := principal D hm hy et ey eq
  exact ⟨r,rd,pow_ne_zero _ hx,pow_ne_zero _ hy,u,v,hu,hv,eu _,ev _,by rw [← eu,← ev];exact e⟩

variable {D} {A B U V : k} {T' X Y : D.Layer D.e}

lemma LocalData.first (h : LocalData D T' A B U V X Y m d) (hd : Odd d) :
    ∃ z w, X=D.C U*(1+D.C (A⁻¹)*T'+T'^2*z) ∧ Y=D.C V*(1+D.C (B⁻¹)*T'+T'^2*w) := by
  obtain ⟨u,v,hu,hv,ex,ey,_⟩ := h.data
  obtain ⟨z,hz⟩ := hu _ hd
  obtain ⟨w,hw⟩ := hv _ hd
  exact ⟨z,w,by rw [ex,hz],by rw [ey,hw]⟩

lemma LocalData.transverse (h : LocalData D T' A B U V X Y m d) (hd : Odd d) (ne : U ≠ A) :
    ∃ c : k, c ≠ 0 ∧ ∃ z, 1+X+Y=T'*(D.C c+T'*z) := by
  obtain ⟨z,w,ex,ey⟩ := h.first hd
  refine ⟨U*A⁻¹+V*B⁻¹,?_,D.C U*z + D.C V*w,?_⟩
  · intro e
    have : U*B+V*A=0 := by
      have ha := h.ha
      have hb := h.hb
      field_simp at e
      simpa [mul_comm] using e
    have h₁ := h.ab
    have h₂ := h.uv
    grind
  · have hc : 1+D.C U + D.C V=0 := by rw [add_assoc,← map_add,h.uv,map_one,CharTwo.add_self_eq_zero]
    rw [ex,ey,map_add,map_mul,map_mul]
    linear_combination hc

lemma LocalData.tangent (h : LocalData D T' A B A B X Y m d) (hd : Odd d) :
    ∃ z, X+Y+X*Y = D.C (1+A*B)+T'+T'^2*z := by
  obtain ⟨z,w,ex,ey⟩ := h.first hd
  have hx : X = D.C A + T'+T'^2*(D.C A*z) := by
    rw [ex,mul_add,mul_add,mul_one,← mul_assoc (D.C A) (D.C _),← map_mul,
      mul_inv_cancel₀ h.ha,map_one]
    ring
  have hy : Y = D.C B + T'+T'^2*(D.C B*w) := by
    rw [ey,mul_add,mul_add,mul_one,← mul_assoc (D.C B) (D.C _),← map_mul,
      mul_inv_cancel₀ h.hb,map_one]
    ring
  let r := D.C A*z
  let s := D.C B*w
  have he : D.C A+D.C B=1 := by rw [← map_add,h.ab,map_one]
  refine ⟨r+s+1+s*(D.C A+T')+r*Y,?_⟩
  rw [hx,hy,map_add,map_one,map_mul]
  unfold r s
  linear_combination (1+T')*he + T'*CharTwo.two_eq_zero (R:=D.Layer D.e)


lemma LocalData.high (h : LocalData D T' A B A B X Y m d) (hm : Odd m) (hd : Odd d)
    {s r : ℕ} (hr : Odd r) (hs : 0<s) (he : d=m+2^s*r ∨ m=d+2^s*r) :
    ∃ c b : k, c*(A*B)^(2^s) = A^(2^s)+A ∧ b*(A*B)^(2^s)=1 ∧
      ∃ z, 1+X+Y = T'^(2^s)*(D.C c+T'*D.C b+T'^2*z) := by
  obtain ⟨u,v,hu,hv,ex,ey,eq⟩ := h.data
  obtain ⟨z,hz⟩ := expand hu hm hd hr hs he
  obtain ⟨w,hw⟩ := expand hv hm hd hr hs he
  let q := 2^s
  refine ⟨A*(A⁻¹)^q+B*(B⁻¹)^q,A*(A⁻¹)^(q+1)+B*(B⁻¹)^(q+1),?_,?_,D.C A*z+D.C B*w,?_⟩
  · have he' : A^q+B^q=1 := by unfold q; rw [← add_pow_expChar_pow,h.ab,one_pow]
    have ee : A*B^q+B*A^q=A^q+A := by
      have h' := h.ab
      grind
    change _ * (A*B)^q = A^q + A
    rw [mul_pow,inv_pow,inv_pow]
    have ha := pow_ne_zero q h.ha
    have hb := pow_ne_zero q h.hb
    calc
      _ = A*B^q+B*A^q := by field_simp
      _ = _ := ee
  · rw [pow_succ,pow_succ (B⁻¹),mul_comm ((A⁻¹)^q),mul_comm ((B⁻¹)^q),
      ← mul_assoc,← mul_assoc B, mul_inv_cancel₀ h.ha,mul_inv_cancel₀ h.hb,one_mul,one_mul,
      ← add_pow_expChar_pow,← mul_pow]
    rw [add_mul, ← mul_assoc, inv_mul_cancel₀ h.ha, one_mul,
      mul_comm A B, ← mul_assoc, inv_mul_cancel₀ h.hb, one_mul,add_comm,h.ab,one_pow]
  · rw [ex,ey]
    unfold q
    simp only [map_add,map_mul,map_pow]
    linear_combination eq + D.C A*hz + D.C B*hw

lemma LocalData.shape (h : LocalData D T' A B U V X Y m d) (hm : Odd m) (hd : Odd d)
    (ne : d ≠ m) :
    ∃ (l : ℕ) (c : k), 0 < l ∧ c ≠ 0 ∧ (∃ z, 1+X+Y = T'^l*(D.C c+T'*z)) ∧
      (1<l → U=A ∧ V=B ∧ (Even l → c*(A*B)^l=A^l+A)) ∧
      (∃ s : ℕ, l=2^s ∨ (l=2^s+1 ∧ A^(2^s)=A)) := by
  by_cases ha : U=A
  · have hb : V=B := by
      have e := h.uv
      rw [ha] at e
      exact add_left_cancel (e.trans h.ab.symm)
    subst U V
    obtain ⟨s,r,hs,hr,he⟩ := gap hm hd ne
    obtain ⟨c,b,hc,hb,z,eq⟩ := h.high hm hd hr hs he
    by_cases hn : c=0
    · rw [hn,zero_mul] at hc
      rw [hn,map_zero,zero_add] at eq
      have hf : A^(2^s)=A := by grind
      have hodd : ¬Even (2^s+1) := by
        have he : Even (2^s) := Even.pow_of_ne_zero (by decide) hs.ne'
        rw [Nat.even_iff] at he ⊢
        omega
      refine ⟨2^s+1,b,Nat.succ_pos _,?_,⟨z,?_⟩,fun _ => ⟨rfl,rfl,fun e => (hodd e).elim⟩,s,.inr ⟨rfl,hf⟩⟩
      · intro he'
        rw [he',zero_mul] at hb
        exact zero_ne_one hb
      · rw [eq,pow_succ];ring
    · exact ⟨2^s,c,by positivity,hn,⟨D.C b+T'*z,by rw [eq];ring⟩,
        fun _ => ⟨rfl,rfl,fun _ => hc⟩,s,.inl rfl⟩
  · obtain ⟨c,hc,z,hz⟩ := h.transverse hd ha
    exact ⟨1,c,by decide,hc,⟨z,by simpa only [pow_one]⟩,by simp,0,.inl rfl⟩

end MSW.Place.Double
