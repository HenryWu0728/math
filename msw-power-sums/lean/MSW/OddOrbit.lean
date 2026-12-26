module

public import MSW.OddDigits
public import MSW.Point

@[expose] public section

/-! For odd degrees the six possible first coordinates form a single orbit
under permutations of the three homogeneous coordinates. -/
noncomputable section
namespace MSW.Place
variable {k : Type*} [Field k]

private theorem seven_injective {s t : k} {n : ℕ} (hn : ¬ 7 ∣ n)
    (hs : s^7=1) (ht : t^7=1) (e : s^n=t^n) : s=t := by
  have cp := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hn
  have tn : t ≠ 0 := by rintro rfl; simp at ht
  have h : (s/t)^((7:ℕ).gcd n) = 1 := pow_gcd_eq_one.mpr
    ⟨by rw [div_pow,hs,ht,div_one],by rw [div_pow,e,div_self (pow_ne_zero _ tn)]⟩
  rw [cp.gcd_eq_one,pow_one] at h
  exact (div_eq_one_iff_eq tn).mp h

variable [CharP k 2]

private theorem seven_orbit {x y z : k} (e : x+y=1) (x7 : x^7=1) (z7 : z^7=1)
    (hx : x ≠ 1) (hz : z ≠ 1) :
    z=x ∨ z=y ∨ x*z=1 ∨ x*z=y ∨ y*z=1 ∨ y*z=x := by
  have h : (z-x)*(z-y)*(x*z-1)*(x*z-y)*(y*z-1)*(y*z-x) = 0 := by grind
  simp only [mul_eq_zero,sub_eq_zero] at h
  tauto

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] (D : Place R k)
  {a b c : ℕ}

omit [IsDomain R] in
theorem odd_unmap (f : R →+* F) (hf : Function.Injective f) {x y : R} {j : ℕ}
    (h : S (f x) (f y) j = 0) : S x y j = 0 := by
  apply hf
  simpa only [S,map_add,map_one,map_pow,map_zero] using h

theorem odd_orbit (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (f : R →+* F) (hf : Function.Injective f)
    (classify : ∀ u v : R, D.rd u ≠ 0 → D.rd v ≠ 0 → Exceptional a b c (f u) (f v) →
      D.rd u^7 = 1 ∧ D.rd v^7 = 1 ∧ ¬ (D.rd u ^ a = D.rd u ^ b ∧ D.rd u ^ b = D.rd u ^ c))
    (x y X Y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (hX : D.rd X ≠ 0) (hY : D.rd Y ≠ 0)
    (p : Exceptional a b c (f x) (f y)) (q : Exceptional a b c (f X) (f Y)) :
    values (b-a) (f x) (f y) = values (b-a) (f X) (f Y) := by
  obtain ⟨rx,_,_⟩ := classify x y hx hy p
  obtain ⟨rX,rY,sep⟩ := classify X Y hX hY q
  have za := odd_unmap f hf q.za
  have zb := odd_unmap f hf q.zb
  have zc := odd_unmap f hf q.zc
  have sum := D.odd_sum za
  have ne : D.rd X ^ a ≠ 1 := by
    intro h
    rw [h] at sum
    exact pow_ne_zero a hY (add_left_cancel (sum.trans (add_zero (1:k)).symm))
  have cp : ¬ 7 ∣ a := by
    rintro ⟨m,em⟩
    apply ne
    rw [em,pow_mul,rX,one_pow]
  have same (u v : R) (hu : D.rd u ≠ 0) (hv : D.rd v ≠ 0)
      (P : Exceptional a b c (f u) (f v)) (e : D.rd X ^ a = D.rd u ^ a) :
      values (b-a) (f u) (f v) = values (b-a) (f X) (f Y) := by
    obtain ⟨ru,rv,_⟩ := classify u v hu hv P
    have ru' := seven_injective cp rX ru e
    have au := odd_unmap f hf P.za
    have h := D.odd_sum au
    rw [←e] at h
    have rv' := seven_injective cp rY rv (add_left_cancel (sum.trans h.symm))
    have eq : X = u ∧ Y = v := by
      by_cases ab : D.rd X ^ a = D.rd X ^ b
      · exact D.odd_unique hb hc ru' rv' zb zc (odd_unmap f hf P.zb) (odd_unmap f hf P.zc)
          (fun t => sep ⟨ab,t⟩)
      exact D.odd_unique ha hb ru' rv' za zb au (odd_unmap f hf P.zb) ab
    rw [eq.1,eq.2]
  have swap (u v : R) (hu : D.rd u ≠ 0) (hv : D.rd v ≠ 0)
      (P : Exceptional a b c (f u) (f v)) (e : D.rd X ^ a = D.rd u ^ a ∨ D.rd X ^ a = D.rd v ^ a) :
      values (b-a) (f u) (f v) = values (b-a) (f X) (f Y) := by
    rcases e with e|e
    · exact same u v hu hv P e
    rw [←values_swap]
    exact same v u hv hu P.swap e
  have project (u v : R) (hu : D.rd u ≠ 0) (hv : D.rd v ≠ 0)
      (P : Exceptional a b c (f u) (f v))
      (e : D.rd u ^ a * D.rd X ^ a = 1 ∨ D.rd u ^ a * D.rd X ^ a = D.rd v ^ a) :
      values (b-a) (f u) (f v) = values (b-a) (f X) (f Y) := by
    obtain ⟨w,ew⟩ := isUnit_iff_dvd_one.mp ((D.un _).mp hu)
    have r := congrArg D.rd ew
    rw [map_one,map_mul] at r
    have hw : D.rd w ≠ 0 := by intro h; rw [h,mul_zero] at r; exact one_ne_zero r
    have fw := congrArg f ew
    rw [map_one,map_mul] at fw
    have fw' : f w = 1/f u := (eq_div_iff P.hx).mpr (by rw [mul_comm,←fw])
    have fv : f (v*w) = f v/f u := by rw [map_mul,fw',←mul_div_assoc,mul_one]
    have Q : Exceptional a b c (f w) (f (v*w)) := by rw [fw',fv]; exact P.div
    have nvw : D.rd (v*w) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hv hw
    have rw' : D.rd u ^ a * D.rd w ^ a = 1 := by rw [←mul_pow,←r,one_pow]
    have g : D.rd X ^ a = D.rd w ^ a ∨ D.rd X ^ a = D.rd (v*w) ^ a := by
      rcases e with e|e
      · exact Or.inl (mul_left_cancel₀ (pow_ne_zero _ hu) (e.trans rw'.symm))
      right
      rw [map_mul,mul_pow,←e,mul_right_comm,rw',one_mul]
    have h := swap w (v*w) hw nvw Q g
    rwa [fw',fv,values_div _ P.hx P.hy] at h
  have e := D.odd_sum (odd_unmap f hf p.za)
  have ne' : D.rd x ^ a ≠ 1 := by
    intro h
    rw [h] at e
    exact pow_ne_zero a hy (add_left_cancel (e.trans (add_zero (1:k)).symm))
  have h := seven_orbit (z:=D.rd X ^ a) e
    (by rw [pow_right_comm,rx,one_pow]) (by rw [pow_right_comm,rX,one_pow]) ne' ne
  rcases h with t|t|t|t|t
  · exact same x y hx hy p t
  · exact swap x y hx hy p (.inr t)
  · exact project x y hx hy p (.inl t)
  · exact project x y hx hy p (.inr t)
  rw [←values_swap]
  exact project y x hy hx p.swap t

end MSW.Place
