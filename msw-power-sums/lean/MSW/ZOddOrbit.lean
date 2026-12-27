module

public import MSW.ZOddDigits

@[expose] public section

/-! For odd degrees the six possible first coordinates form a single orbit
under permutations of the three homogeneous coordinates. -/
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {k : Type*} [Field k]

private theorem zseven_injective {s t : k} {n : ℕ} (hn : ¬ 7 ∣ n)
    (hs : s^7=1) (ht : t^7=1) (e : s^n=t^n) : s=t := by
  have cp := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hn
  have tn : t ≠ 0 := by rintro rfl; simp at ht
  have h : (s/t)^((7:ℕ).gcd n) = 1 := pow_gcd_eq_one.mpr
    ⟨by rw [div_pow,hs,ht,div_one],by rw [div_pow,e,div_self (pow_ne_zero _ tn)]⟩
  rw [cp.gcd_eq_one,pow_one] at h
  exact (div_eq_one_iff_eq tn).mp h

variable [CharP k 2]

private theorem zseven_orbit {x y z : k} (e : x+y=1) (x7 : x^7=1) (z7 : z^7=1)
    (hx : x ≠ 1) (hz : z ≠ 1) :
    z=x ∨ z=y ∨ x*z=1 ∨ x*z=y ∨ y*z=1 ∨ y*z=x := by
  have h : (z-x)*(z-y)*(x*z-1)*(x*z-y)*(y*z-1)*(y*z-x) = 0 := by grind
  simp only [mul_eq_zero,sub_eq_zero] at h
  tauto

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] (D : Place R k)
  {a b c : ℕ}

omit [IsDomain R] in
private theorem zodd_swap {x y : F} (p : SignedExceptional a b c x y) :
    SignedExceptional a b c y x := by
  refine ⟨p.hy,p.hx, by simpa only [S,add_right_comm] using p.za,
    by simpa only [S,add_right_comm] using p.zb, by simpa only [S,add_right_comm] using p.zc, ?_⟩
  rintro ⟨n,hn,h₁,h₂⟩
  exact p.nt ⟨n,hn,h₂,h₁⟩

omit [IsDomain R] in
private theorem zodd_div {x y : F} (p : SignedExceptional a b c x y) :
    SignedExceptional a b c (1/x) (y/x) := by
  have hx := p.hx
  have fix {u v : F} {n : ℕ} (hu : u ≠ 0) (e : S u v n=0) :
      S (1/u) (v/u) n=0 := by
    unfold S at *
    rw [div_pow,div_pow,one_pow]
    field_simp
    linear_combination e
  refine ⟨div_ne_zero one_ne_zero hx, div_ne_zero p.hy hx,
    by simpa [div_eq_mul_inv,mul_comm] using fix (inv_ne_zero hx) p.za,
    fix hx p.zb,fix hx p.zc,?_⟩
  rintro ⟨n,hn,h₁,h₂⟩
  rw [div_pow,one_pow,div_eq_iff (pow_ne_zero n hx),one_mul] at h₁
  rw [div_pow,← h₁,div_one] at h₂
  exact p.nt ⟨n,hn,h₁.symm,h₂⟩

omit [CharP k 2] in
theorem zodd_unmap_neg (f : R →+* F) (hf : Function.Injective f) {x y : R}
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (h : S (f x)⁻¹ (f y)⁻¹ a = 0) : ZS x y (-(a:ℤ)) = 0 := by
  apply hf
  simpa only [ZS,S,map_add,map_one,map_zero,zp_apply f ((D.un _).mp hx),
    zp_apply f ((D.un _).mp hy),zpow_neg,zpow_natCast,inv_pow] using h

theorem zodd_orbit (hb : Odd b) (hc : Odd c) (ha : Odd a)
    (f : R →+* F) (hf : Function.Injective f)
    (classify : ∀ u v : R, D.rd u ≠ 0 → D.rd v ≠ 0 → SignedExceptional a b c (f u) (f v) →
      D.rd u^7 = 1 ∧ D.rd v^7 = 1 ∧ ¬ (D.rd u ^ b = D.rd u ^ c ∧ D.rd u ^ c = D.rd u ^ (-(a:ℤ))))
    (x y X Y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (hX : D.rd X ≠ 0) (hY : D.rd Y ≠ 0)
    (p : SignedExceptional a b c (f x) (f y)) (q : SignedExceptional a b c (f X) (f Y)) :
    values (c-b) (f x) (f y) = values (c-b) (f X) (f Y) := by
  obtain ⟨rx,_,_⟩ := classify x y hx hy p
  obtain ⟨rX,rY,sep⟩ := classify X Y hX hY q
  have za := odd_unmap f hf q.zb
  have zb := odd_unmap f hf q.zc
  have zc := D.zodd_unmap_neg f hf hX hY q.za
  have sum := D.odd_sum za
  have ne : D.rd X ^ b ≠ 1 := by
    intro h
    rw [h] at sum
    exact pow_ne_zero b hY (add_left_cancel (sum.trans (add_zero (1:k)).symm))
  have cp : ¬ 7 ∣ b := by
    rintro ⟨m,em⟩
    apply ne
    rw [em,pow_mul,rX,one_pow]
  have same (u v : R) (hu : D.rd u ≠ 0) (hv : D.rd v ≠ 0)
      (P : SignedExceptional a b c (f u) (f v)) (e : D.rd X ^ b = D.rd u ^ b) :
      values (c-b) (f u) (f v) = values (c-b) (f X) (f Y) := by
    obtain ⟨ru,rv,_⟩ := classify u v hu hv P
    have ru' := zseven_injective cp rX ru e
    have au := odd_unmap f hf P.zb
    have h := D.odd_sum au
    rw [←e] at h
    have rv' := zseven_injective cp rY rv (add_left_cancel (sum.trans h.symm))
    have eq : X = u ∧ Y = v := by
      by_cases ab : D.rd X ^ b = D.rd X ^ c
      · have e : D.rd X ^ (c:ℤ) ≠ D.rd X ^ (-(a:ℤ)) := by
          rw [zpow_natCast]
          exact fun t => sep ⟨ab,t⟩
        apply D.zodd_unique (m:=(c:ℤ)) (n:=-(a:ℤ)) (by exact_mod_cast hc) (by
          rw [Int.odd_iff]
          rw [Nat.odd_iff] at ha
          omega) ru' rv' _ zc _ (D.zodd_unmap_neg f hf hu hv P.za) e
        · simpa only [ZS,S,zp_nat] using zb
        · simpa only [ZS,S,zp_nat] using odd_unmap f hf P.zc
      exact D.odd_unique hb hc ru' rv' za zb au (odd_unmap f hf P.zc) ab
    rw [eq.1,eq.2]
  have swap (u v : R) (hu : D.rd u ≠ 0) (hv : D.rd v ≠ 0)
      (P : SignedExceptional a b c (f u) (f v)) (e : D.rd X ^ b = D.rd u ^ b ∨ D.rd X ^ b = D.rd v ^ b) :
      values (c-b) (f u) (f v) = values (c-b) (f X) (f Y) := by
    rcases e with e|e
    · exact same u v hu hv P e
    rw [←values_swap]
    exact same v u hv hu (zodd_swap P) e
  have project (u v : R) (hu : D.rd u ≠ 0) (hv : D.rd v ≠ 0)
      (P : SignedExceptional a b c (f u) (f v))
      (e : D.rd u ^ b * D.rd X ^ b = 1 ∨ D.rd u ^ b * D.rd X ^ b = D.rd v ^ b) :
      values (c-b) (f u) (f v) = values (c-b) (f X) (f Y) := by
    obtain ⟨w,ew⟩ := isUnit_iff_dvd_one.mp ((D.un _).mp hu)
    have r := congrArg D.rd ew
    rw [map_one,map_mul] at r
    have hw : D.rd w ≠ 0 := by intro h; rw [h,mul_zero] at r; exact one_ne_zero r
    have fw := congrArg f ew
    rw [map_one,map_mul] at fw
    have fw' : f w = 1/f u := (eq_div_iff P.hx).mpr (by rw [mul_comm,←fw])
    have fv : f (v*w) = f v/f u := by rw [map_mul,fw',←mul_div_assoc,mul_one]
    have Q : SignedExceptional a b c (f w) (f (v*w)) := by rw [fw',fv]; exact zodd_div P
    have nvw : D.rd (v*w) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hv hw
    have rw' : D.rd u ^ b * D.rd w ^ b = 1 := by rw [←mul_pow,←r,one_pow]
    have g : D.rd X ^ b = D.rd w ^ b ∨ D.rd X ^ b = D.rd (v*w) ^ b := by
      rcases e with e|e
      · exact Or.inl (mul_left_cancel₀ (pow_ne_zero _ hu) (e.trans rw'.symm))
      right
      rw [map_mul,mul_pow,←e,mul_right_comm,rw',one_mul]
    have h := swap w (v*w) hw nvw Q g
    rwa [fw',fv,values_div _ P.hx P.hy] at h
  have e := D.odd_sum (odd_unmap f hf p.zb)
  have ne' : D.rd x ^ b ≠ 1 := by
    intro h
    rw [h] at e
    exact pow_ne_zero b hy (add_left_cancel (e.trans (add_zero (1:k)).symm))
  have h := zseven_orbit (z:=D.rd X ^ b) e
    (by rw [pow_right_comm,rx,one_pow]) (by rw [pow_right_comm,rX,one_pow]) ne' ne
  rcases h with t|t|t|t|t
  · exact same x y hx hy p t
  · exact swap x y hx hy p (.inr t)
  · exact project x y hx hy p (.inl t)
  · exact project x y hx hy p (.inr t)
  rw [←values_swap]
  exact project y x hy hx (zodd_swap p) t

end MSW.Place
