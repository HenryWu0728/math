module

public import MSW.OddBase

@[expose] public section

/-!
Simultaneous approximation in the Teichmüller subring.  The relation
`Teich q` records the same arithmetic expression evaluated before and
after applying the q-th iterate of Frobenius to its parameters.  The
ambient ring need not have a Frobenius lift.
-/
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k)

inductive Teich (q : ℕ) : R → R → Prop
  | lift (a : k) : Teich q (D.lf a) (D.lf (a^(2^q)))
  | add {x y u v} : Teich q x y → Teich q u v → Teich q (x+u) (y+v)
  | sub {x y u v} : Teich q x y → Teich q u v → Teich q (x-u) (y-v)
  | mul {x y u v} : Teich q x y → Teich q u v → Teich q (x*u) (y*v)

def Unram (x : R) : Prop := ∀ n : ℕ, ∃ z, D.Teich 0 z z ∧ (2:R)^n ∣ x-z

variable {D} {q n : ℕ} {x y u v : R}

theorem Teich.zero : D.Teich q 0 0 := by simpa using (Teich.lift (D:=D) (q:=q) 0)
theorem Teich.one : D.Teich q 1 1 := by simpa using (Teich.lift (D:=D) (q:=q) 1)
theorem Teich.two : D.Teich q 2 2 := by
  simpa only [one_add_one_eq_two] using (Teich.one (D:=D) (q:=q)).add Teich.one

theorem Teich.pow (h : D.Teich q x y) (n : ℕ) : D.Teich q (x^n) (y^n) := by
  induction n with
  | zero => simpa using (Teich.one (D:=D) (q:=q))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Teich.left (h : D.Teich q x y) : D.Teich 0 x x := by
  induction h with
  | lift a => simpa only [pow_zero,pow_one] using (Teich.lift (D:=D) (q:=0) a)
  | add _ _ e f => exact e.add f
  | sub _ _ e f => exact e.sub f
  | mul _ _ e f => exact e.mul f

theorem Teich.right (h : D.Teich q x y) : D.Teich 0 y y := by
  induction h with
  | lift a => simpa only [pow_zero,pow_one] using (Teich.lift (D:=D) (q:=0) (a^(2^q)))
  | add _ _ e f => exact e.add f
  | sub _ _ e f => exact e.sub f
  | mul _ _ e f => exact e.mul f

theorem Teich.remap (h : D.Teich 0 x y) (q : ℕ) : ∃ v, D.Teich q x v := by
  induction h with
  | lift a => exact ⟨_,.lift a⟩
  | add _ _ e f => exact ⟨_,e.choose_spec.add f.choose_spec⟩
  | sub _ _ e f => exact ⟨_,e.choose_spec.sub f.choose_spec⟩
  | mul _ _ e f => exact ⟨_,e.choose_spec.mul f.choose_spec⟩

theorem Teich.unram (h : D.Teich 0 x x) : D.Unram x := fun n => ⟨x,h,by simp⟩

theorem Unram.add (h : D.Unram x) (g : D.Unram y) : D.Unram (x+y) := by
  intro n
  obtain ⟨u,s,a⟩ := h n
  obtain ⟨v,t,b⟩ := g n
  exact ⟨_,s.add t,by rw [show x+y-(u+v)=x-u+(y-v) by ring]; exact dvd_add a b⟩

theorem Unram.sub (h : D.Unram x) (g : D.Unram y) : D.Unram (x-y) := by
  intro n
  obtain ⟨u,s,a⟩ := h n
  obtain ⟨v,t,b⟩ := g n
  exact ⟨_,s.sub t,by rw [show x-y-(u-v)=x-u-(y-v) by ring]; exact dvd_sub a b⟩

theorem Unram.mul (h : D.Unram x) (g : D.Unram y) : D.Unram (x*y) := by
  intro n
  obtain ⟨u,s,a⟩ := h n
  obtain ⟨v,t,b⟩ := g n
  refine ⟨_,s.mul t,?_⟩
  rw [show x*y-u*v=(x-u)*y+u*(y-v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_right b _)

theorem Unram.pow (h : D.Unram x) (n : ℕ) : D.Unram (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Teich.one.unram
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem unram_lift (D : Place R k) (a : k) : D.Unram (D.lf a) :=
  (show D.Teich 0 (D.lf a) (D.lf a) by simpa using (Teich.lift (D:=D) (q:=0) a)).unram

theorem Unram.approx (h : D.Unram x) (n : ℕ) : ∃ z, D.Teich 0 z z ∧ D.Lo (x-z) n := by
  obtain ⟨z,g,t⟩ := h n
  exact ⟨z,g,((D.at_two.pow n).lo.down (by have := D.ep; nlinarith) : D.Lo _ n).trans t⟩

variable [CharP k 2]

theorem Teich.res (h : D.Teich q x y) : D.rd y = D.rd x^(2^q) := by
  induction h with
  | lift a => simp
  | add _ _ e f => rw [map_add,map_add,add_pow_expChar_pow,e,f]
  | sub _ _ e f => rw [map_sub,map_sub,sub_pow_expChar_pow,e,f]
  | mul _ _ e f => rw [map_mul,map_mul,mul_pow,e,f]

variable [PerfectRing k 2]

theorem Teich.mod_two (h : D.Teich q x y) : D.tr D.e x = D.C (D.rd x) := by
  induction h with
  | lift a => simp [C]
  | add _ _ e f => rw [map_add,map_add,map_add,e,f]
  | sub _ _ e f => rw [map_sub,map_sub,map_sub,e,f]
  | mul _ _ e f => rw [map_mul,map_mul,map_mul,e,f]

theorem Unram.two (h : D.Unram x) : (2:R) ∣ x-D.lf (D.rd x) := by
  obtain ⟨z,g,t⟩ := h.approx D.e
  have e := t.red D.ep
  rw [map_sub,sub_eq_zero] at e
  exact D.at_two.dvd (D.same.mp (t.eq.trans (g.mod_two.trans (by rw [e]; rfl))))

private theorem Teich.split (h : D.Teich q x y) :
    ∃ u v a b, D.Teich q u v ∧ D.Teich q a b ∧ x=u^2+2*a ∧ y=v^2+2*b := by
  induction h with
  | lift a =>
    obtain ⟨b,rfl⟩ := (frobeniusEquiv k 2).surjective a
    refine ⟨_,_,0,0,.lift b,.zero,?_,?_⟩
    · change D.lf (b^2) = _
      simp
    · change D.lf ((b^2)^(2^q)) = _
      rw [pow_right_comm]
      simp
  | add _ _ e f =>
    obtain ⟨u,v,a,b,h,g,rfl,rfl⟩ := e
    obtain ⟨s,t,c,d,i,j,rfl,rfl⟩ := f
    exact ⟨_,_,_,_,h.add i,(g.add j).sub (h.mul i),by ring,by ring⟩
  | sub _ _ e f =>
    obtain ⟨u,v,a,b,h,g,rfl,rfl⟩ := e
    obtain ⟨s,t,c,d,i,j,rfl,rfl⟩ := f
    exact ⟨_,_,_,_,h.sub i,(g.sub j).add ((h.sub i).mul i),by ring,by ring⟩
  | mul _ _ e f =>
    obtain ⟨u,v,a,b,h,g,rfl,rfl⟩ := e
    obtain ⟨s,t,c,d,i,j,rfl,rfl⟩ := f
    exact ⟨_,_,_,_,h.mul i,(((h.pow 2).mul j).add (g.mul (i.pow 2))).add
      (Teich.two.mul (g.mul j)),by ring,by ring⟩

/-- Approximate both halves recursively, using (u² + 2a)/2 = 2(u/2)² + a. -/
private theorem Teich.halves (n : ℕ) (h : D.Teich q x y) (hz : D.rd x=0) :
    ∃ u v, D.Teich q u v ∧ (2:R)^(n+1) ∣ x-2*u ∧ (2:R)^(n+1) ∣ y-2*v := by
  induction n generalizing x y with
  | zero =>
    refine ⟨0,0,.zero,?_,?_⟩
    · simpa using D.at_two.dvd (D.vanish.mp (h.mod_two.trans (by rw [hz,map_zero])))
    · have hy : D.rd y=0 := by rw [h.res,hz,zero_pow (by positivity)]
      simpa using D.at_two.dvd (D.vanish.mp (h.right.mod_two.trans (by rw [hy,map_zero])))
  | succ n ih =>
    obtain ⟨u,v,a,b,ht,g,ex,ey⟩ := h.split
    have hu : D.rd u = 0 := by
      rw [ex,map_add,map_pow,map_mul,map_ofNat,show (2:k)=0 from CharTwo.two_eq_zero,zero_mul,add_zero] at hz
      by_contra h; exact pow_ne_zero _ h hz
    obtain ⟨r,s,t,i,j⟩ := ih ht hu
    have step {w z : R} (d : (2:R)^(n+1) ∣ w-2*z) :
        (2:R)^(n+1+1) ∣ w^2-4*z^2 := by
      rw [pow_succ _ (n+1),show w^2-4*z^2=(w-2*z)*(w+2*z) by ring]
      have t := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans d
      exact mul_dvd_mul d (by rw [show w+2*z=w-2*z+2*(2*z) by ring]; exact dvd_add t (dvd_mul_right _ _))
    refine ⟨_,_,(Teich.two.mul (t.pow 2)).add g,?_,?_⟩
    · rw [ex,show u^2+2*a-2*(2*r^2+a)=u^2-4*r^2 by ring]; exact step i
    · rw [ey,show v^2+2*b-2*(2*s^2+b)=v^2-4*s^2 by ring]; exact step j


theorem Teich.transport (h : D.Teich q x y) (e : (2:R)^n ∣ x) : (2:R)^n ∣ y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have d := (dvd_pow_self (2:R) (Nat.succ_ne_zero n)).trans e
    have rd := Lo.red (D.at_two.lo.trans d) D.ep
    obtain ⟨u,v,g,a,b⟩ := h.halves n rd
    have u0 : (2:R)^(n+1) ∣ 2*u := by simpa using dvd_sub e a
    rw [pow_succ',mul_dvd_mul_iff_left D.at_two.ne] at u0
    have v0 := mul_dvd_mul_left (2:R) (ih g u0)
    rw [←pow_succ'] at v0
    simpa using dvd_add b v0

theorem Unram.half (h : D.Unram (2*x)) : D.Unram x := by
  intro n
  obtain ⟨z,g,t⟩ := h (n+1)
  have d : (2:R) ∣ z := by
    simpa using dvd_sub (dvd_mul_right (2:R) x) ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans t)
  have rd := Lo.red (D.at_two.lo.trans d) D.ep
  obtain ⟨u,v,j,a,_⟩ := g.halves n rd
  have e := dvd_add t a
  rw [sub_add_sub_cancel,←mul_sub,pow_succ',mul_dvd_mul_iff_left D.at_two.ne] at e
  exact ⟨u,j.left,e⟩

theorem Unram.unit_div (h : D.Unram (x*y)) (g : D.Unram y) (hy : D.rd y ≠ 0) :
    D.Unram x := by
  have a : ∀ n : ℕ, ∃ z, D.Unram z ∧ (2:R)^n ∣ x-z := by
    intro n
    induction n with
    | zero => exact ⟨0,Teich.zero.unram,by simp⟩
    | succ n ih =>
      obtain ⟨z,hz,w,e⟩ := ih
      have t := D.unram_lift ((D.rd y)⁻¹)
      have u : (2:R) ∣ 1-y*D.lf ((D.rd y)⁻¹) := by
        have p := (Teich.one.unram.sub (g.mul t)).two
        simpa [hy] using p
      refine ⟨z + (x*y-z*y)*D.lf ((D.rd y)⁻¹), hz.add ((h.sub (hz.mul g)).mul t),?_⟩
      rw [show x-(z+(x*y-z*y)*D.lf ((D.rd y)⁻¹))=(x-z)*(1-y*D.lf ((D.rd y)⁻¹)) by ring,e,pow_succ]
      exact mul_dvd_mul (dvd_mul_right _ _) u
  intro n
  obtain ⟨z,gz,d⟩ := a n
  obtain ⟨u,hu,t⟩ := gz n
  exact ⟨u,hu,by simpa using dvd_add d t⟩

theorem Unram.div (h : D.Unram (x*y)) (g : D.Unram y) (hy : y ≠ 0) :
    D.Unram x := by
  obtain ⟨n,hn⟩ := D.at_some hy
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    by_cases ne : D.rd y ≠ 0
    · exact h.unit_div g ne
    have z := g.two
    rw [not_not] at ne
    rw [ne,map_zero,sub_zero] at z
    obtain ⟨w,rfl⟩ := z
    have wn : w ≠ 0 := right_ne_zero_of_mul hy
    obtain ⟨i,hi⟩ := D.at_some wn
    have eq := hn.unique (D.at_two.mul hi)
    rw [mul_left_comm] at h
    exact ih i (by have := D.ep; omega) h.half g.half wn hi


omit [PerfectRing k 2] in
private theorem odd_approx (D : Place R k) {m e : ℕ} (hm : Odd m) (he : Odd e)
    {x y : R} (zm : S x y m = 0) (ze : S x y e = 0) (ne : D.rd x ^ m ≠ D.rd x ^ e)
    (n : ℕ) : ∃ u v, D.Unram u ∧ D.Unram v ∧ D.Lo (x-u) (n+1) ∧ D.Lo (y-v) (n+1) := by
  induction n with
  | zero =>
    exact ⟨_,_,D.unram_lift (D.rd x),D.unram_lift (D.rd y),D.small (by simp),D.small (by simp)⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,du,dv⟩ := ih
    have rx := du.red (by omega)
    have ry := dv.red (by omega)
    rw [map_sub,sub_eq_zero] at rx ry
    obtain ⟨a,b,c,d,ex,ey⟩ := D.odd_solve hm he rx ry zm ze ne
    have low {j : ℕ} (z : S x y j = 0) : D.Lo (S u v j) (n+1) := by
      apply D.vanish.mp
      rw [←map_zero (D.tr (n+1)),←z]
      simp only [S,map_add,map_pow,du.eq,dv.eq]
    have un (j : ℕ) : D.Unram (S u v j) :=
      (Teich.one.unram.add (hu.pow j)).add (hv.pow j)
    have step {x w a b : R} (hw : D.Unram w) (h : x-w=a*S u v m+b*S u v e) :
        ∃ z, D.Unram z ∧ D.Lo (x-z) (n+1+1) := by
      let A := D.lf (D.rd a)
      let B := D.lf (D.rd b)
      refine ⟨w+(A*S u v m+B*S u v e), hw.add
        (((D.unram_lift _).mul (un m)).add ((D.unram_lift _).mul (un e))),?_⟩
      rw [show x-(w+(A*S u v m+B*S u v e))=S u v m*(a-A)+S u v e*(b-B) by linear_combination h]
      exact ((low zm).mul (D.small (by simp [A]))).add ((low ze).mul (D.small (by simp [B])))
    obtain ⟨s,hs,ds⟩ := step hu ex
    obtain ⟨t,ht,dt⟩ := step hv ey
    exact ⟨s,t,hs,ht,ds,dt⟩

omit [PerfectRing k 2] in
theorem odd_unram (D : Place R k) {m e : ℕ} (hm : Odd m) (he : Odd e)
    {x y : R} (zm : S x y m = 0) (ze : S x y e = 0) (ne : D.rd x ^ m ≠ D.rd x ^ e) :
    D.Unram x ∧ D.Unram y := by
  have fix {u w : R} (n : ℕ) (hw : D.Unram w) (h : D.Lo (u-w) (D.e*n+1)) :
      ∃ z, D.Teich 0 z z ∧ (2:R)^n ∣ u-z := by
    obtain ⟨z,g,d⟩ := hw n
    exact ⟨z,g,by simpa using dvd_add ((D.at_two.pow n).dvd (h.down (Nat.le_succ _))) d⟩
  constructor <;> intro n
  · obtain ⟨u,v,hu,_,i,_⟩ := D.odd_approx hm he zm ze ne (D.e*n)
    exact fix n hu i
  · obtain ⟨u,v,_,hv,_,j⟩ := D.odd_approx hm he zm ze ne (D.e*n)
    exact fix n hv j

end MSW.Place
