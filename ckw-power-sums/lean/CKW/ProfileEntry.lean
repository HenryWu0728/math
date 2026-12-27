module
public import CKW.ProfileDigit

@[expose] public section
noncomputable section
namespace CKW.Profile

variable {k F : Type*} [Field k] [Field F] {x y z z' : k}
variable {m d e l r h h' s u : ℕ}

theorem order_pos (m d s : ℕ) (x : k) : 0 < order m d s x := by
  unfold order
  split_ifs <;> positivity

theorem Entry.pos (p : Entry m d e l r x y h z) : 0 < h := by
  obtain ⟨s,_,_,_,_,_,ho,_⟩ := p.test
  rw [ho]
  exact order_pos _ _ _ _

theorem Entry.ge (p : Entry m d e l r x y h z) : 3^r ≤ h := by
  obtain ⟨_,_,t,_,_,_,_,ho,_⟩ := p.test
  rw [ho]
  exact Nat.le_mul_of_pos_right _ (order_pos _ _ _ _)

/-- Nonvanishing of the initial coefficient in each branch of the test. -/
theorem lead_ne [CharP k 3] (hd : ¬3∣d) (nx : x ≠ 0) (ny : y ≠ 0)
    (sm : 1+x^m+y^m = 0) (sd : 1+x^d+y^d = 0) (du : Digit m d s u) :
    lead m d s u x y ≠ 0 := by
  have xm := pow_ne_zero m nx
  have ym := pow_ne_zero m ny
  have nD := inv_ne_zero (mul_ne_zero xm ym)
  have nu : (u:k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 u).mp du.1
  have nc := mul_ne_zero nu (pow_ne_zero (3^s) nD)
  simp only [lead]
  split_ifs with eq hs hq
  · exact neg_ne_zero.mpr nD
  · exact neg_ne_zero.mpr nc
  · exact mul_ne_zero nc (sub_ne_zero.mpr hq)
  have n : ((1+3^s*u : ℕ) : k) ≠ 0 := by
    intro h
    apply hd
    exact (du.2.dvd_iff (dvd_pow_self 3 (Nat.succ_ne_zero s))).mpr
      (dvd_mul_of_dvd_right ((CharP.cast_eq_zero_iff k 3 _).mp h) _)
  intro hn
  rw [add_neg_eq_zero,← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff xm ym,
    mul_assoc,mul_assoc] at hn
  have diff := mul_left_cancel₀ n hn
  apply eq
  linear_combination x^d * sm - x^m * sd - diff

theorem Entry.nz [CharP k 3] (p : Entry m d e l r x y h z) (hd : ¬3∣d) : z ≠ 0 := by
  obtain ⟨s,u,_,_,du,_,_,_,hz,_⟩ := p.test
  have hn := lead_ne hd p.nx p.ny p.sm p.sd du
  rw [hz,constant]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hn)))
    (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ p.nx) (pow_ne_zero _ p.ny)))

/-- The ternary witnesses may differ, but neither output depends on their choice. -/
theorem Entry.unique [CharP k 3] (p : Entry m d e l r x y h z)
    (q : Entry m d e l r x y h' z') (hm : ¬3∣m) : h=h' ∧ z=z' := by
  obtain ⟨s,u,_,_,du,_,ho,_,hz,_⟩ := p.test
  obtain ⟨t,v,_,_,dv,_,ho',_,hz',_⟩ := q.test
  obtain ⟨rfl,huv⟩ := Digit.unique k hm du dv
  refine ⟨ho.trans ho'.symm,?_⟩
  rw [hz,hz']
  simp only [constant,lead,Nat.cast_add,Nat.cast_mul,huv]

open scoped Classical

theorem order_map (i : k →+* F) (m d s : ℕ) (x : k) :
    order m d s (i x) = order m d s x := by
  unfold order
  exact if_congr (by rw [←map_pow,←map_pow,i.injective.eq_iff])
    (if_congr (by rw [←map_pow,←map_pow,i.injective.eq_iff]) rfl rfl) rfl

theorem lead_map (i : k →+* F) (m d s u : ℕ) (x y : k) :
    lead m d s u (i x) (i y) = i (lead m d s u x y) := by
  simp only [lead,apply_ite i,map_mul,map_pow,map_inv₀,map_neg,map_add,map_sub,map_natCast]
  exact if_congr (by rw [←map_pow,←map_pow,i.injective.eq_iff])
    (if_congr Iff.rfl rfl
      (if_congr (by rw [←map_pow,←map_pow,i.injective.eq_iff]) rfl rfl)) rfl

theorem constant_map (i : k →+* F) (m d s u l : ℕ) (x y : k) :
    constant m d s u l (i x) (i y) = i (constant m d s u l x y) := by
  simp only [constant,lead_map,map_mul,map_pow,map_inv₀,map_neg]

/-- An embedding preserves the full tuple of ternary witnesses. -/
theorem Entry.map (p : Entry m d e l r x y h z) (i : k →+* F) :
    Entry m d e l r (i x) (i y) h (i z) := by
  have eq (a : ℕ) (hs : 1+x^a+y^a = 0) : 1+(i x)^a+(i y)^a = 0 := by
    simpa only [map_add,map_one,map_pow,map_zero] using congrArg i hs
  obtain ⟨s,u,t,v,du,ev,ho,ho',hz,hz'⟩ := p.test
  refine ⟨p.dm,p.em,(map_ne_zero_iff i i.injective).mpr p.nx,
    (map_ne_zero_iff i i.injective).mpr p.ny,eq _ p.sm,eq _ p.sd,eq _ p.se,
    s,u,t,v,du,ev,?_,?_,?_,?_⟩
  · rwa [order_map]
  · rwa [order_map]
  · rw [constant_map,hz]
  · rw [constant_map,hz']

/-- The common constant descends as soon as the two coordinates do. -/
theorem Entry.descend (i : k →+* F) {w : F} (p : Entry m d e l r (i x) (i y) h w) :
    ∃ z, Entry m d e l r x y h z ∧ i z = w := by
  have eq (a : ℕ) (hs : 1+(i x)^a+(i y)^a = 0) : 1+x^a+y^a = 0 := by
    apply i.injective
    rwa [map_add,map_add,map_one,map_pow,map_pow,map_zero]
  obtain ⟨s,u,t,v,du,ev,ho,ho',hz,hz'⟩ := p.test
  rw [order_map] at ho ho'
  rw [constant_map] at hz hz'
  refine ⟨constant m d s u l x y,?_,hz.symm⟩
  exact ⟨p.dm,p.em,(map_ne_zero_iff i i.injective).mp p.nx,
    (map_ne_zero_iff i i.injective).mp p.ny,eq _ p.sm,eq _ p.sd,eq _ p.se,
    s,u,t,v,du,ev,ho,ho',rfl,i.injective (hz.symm.trans hz')⟩

theorem Entry.comap (i : k →+* F) (p : Entry m d e l r (i x) (i y) h (i z)) :
    Entry m d e l r x y h z := by
  obtain ⟨w,q,hw⟩ := p.descend i
  rwa [← i.injective hw]


/-- On each residue pair the remaining search uses only four possible
pairs of digits. The exponents are the valuations of the absolute differences. -/
theorem finite_test [CharP k 3] (hm : ¬3∣m) (hd : ¬3∣d) (he : ¬3∣e) :
    Entry m d e l r x y h z ↔
      d ≠ m ∧ e ≠ m ∧ x ≠ 0 ∧ y ≠ 0 ∧
      1+x^m+y^m=0 ∧ 1+x^d+y^d=0 ∧ 1+x^e+y^e=0 ∧
      let a := vIndex ((d-m)+(m-d))
      let b := vIndex ((e-m)+(m-e))
      ∃ u v : ℕ, (u=1 ∨ u=2) ∧ (v=1 ∨ v=2) ∧
        Digit m d a u ∧ Digit m e b v ∧
        h = order m d a x ∧ h = 3^r * order m e b x ∧
        z = constant m d a u l x y ∧ z = constant m e b v (l+r) x y := by
  constructor
  · intro p
    obtain ⟨s,u,t,v,du,ev,ho,ho',hz,hz'⟩ := p.test
    obtain ⟨a,ha,da⟩ := digit_exists hm hd p.dm
    obtain ⟨b,hb,eb⟩ := digit_exists hm he p.em
    obtain ⟨rfl,ua⟩ := Digit.unique k hm da du
    obtain ⟨rfl,vb⟩ := Digit.unique k hm eb ev
    refine ⟨p.dm,p.em,p.nx,p.ny,p.sm,p.sd,p.se,a,b,ha,hb,da,eb,ho,ho',?_,?_⟩
    · rw [hz];simp only [constant,lead,Nat.cast_add,Nat.cast_mul,ua]
    · rw [hz'];simp only [constant,lead,Nat.cast_add,Nat.cast_mul,vb]
  · rintro ⟨dm,em,nx,ny,sm,sd,se,a,b,_,_,da,eb,hq⟩
    exact ⟨dm,em,nx,ny,sm,sd,se,_,a,_,b,da,eb,hq⟩

end CKW.Profile
