module

public import CKW.Adjustment
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

noncomputable section
namespace CKW
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {x y : R} {m d j l t : ℕ}
variable [CharP k 3] [PerfectRing k 3]

def vIndex (a : ℕ) := multiplicity 3 a
def coreIndex (a : ℕ) := a / 3^vIndex a

/-- For an ordered pair a < b, only equal index valuations contribute. -/
def gap (a b : ℕ) :=
  if vIndex a = vIndex b then vIndex (coreIndex b - coreIndex a) else 0

def spacing (a b c : ℕ) := max (gap a b) (max (gap a c) (gap b c))

def Mixed (a b c : ℕ) := ¬(vIndex a = vIndex b ∧ vIndex b = vIndex c)

lemma vIndex_mul {a : ℕ} (ha : 0<a) (q : ℕ) :
    vIndex (a*3^q) = vIndex a + q := by
  unfold vIndex
  rw [Nat.multiplicity_mul ha.ne' (by positivity),Nat.multiplicity_prime_pow]

lemma core_aux {a : ℕ} (h : ¬3 ∣ a) (q : ℕ) :
    vIndex (a*3^q)=q ∧ coreIndex (a*3^q)=a := by
  have e : vIndex (a*3^q)=q := by
    rw [vIndex_mul (by omega),vIndex,multiplicity_eq_zero_of_not_dvd h,zero_add]
  exact ⟨e,by rw [coreIndex,e,Nat.mul_div_cancel _ (by positivity)]⟩

variable {a b c s : ℕ}

lemma gap_sep (h : a < b) (hs : gap a b ≤ s) : Separated a b s := by
  intro q i j hi hj h1 h2 n e
  subst a b
  have hij := (Nat.mul_lt_mul_right (by positivity)).mp h
  obtain ⟨hi,hi'⟩ := core_aux h1 q
  obtain ⟨hj,hj'⟩ := core_aux h2 q
  simp only [gap,hi,hj,ite_true,hi',hj'] at hs
  exact le_trans ((multiplicity_dvd_iff_le (by omega : j-i ≠ 0)).mp
    ((Nat.modEq_iff_dvd' hij.le).mp e.symm)) hs

lemma Separated.reduce (h : Separated (a*3) (b*3) s) : Separated a b s := by
  intro q i j hi hj
  exact h (q+1) i j (by rw [hi,pow_succ,mul_assoc]) (by rw [hj,pow_succ,mul_assoc])

lemma Place.no_near (corr : D.Adjust) (ha : 0<a) (ab : a<b) (bc : b<c)
    (mixed : Mixed a b c) (sab : Separated a b s) (sac : Separated a c s) (sbc : Separated b c s)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : D.Lo (S x y a) (D.prec s)) (zb : D.Lo (S x y b) (D.prec s))
    (zc : D.Lo (S x y c) (D.prec s)) : False := by
  induction a using Nat.strong_induction_on generalizing b c x y with
  | ind a ih =>
    have bp := ha.trans ab
    have cp := bp.trans bc
    by_cases a3 : 3 ∣ a
    · by_cases b3 : 3 ∣ b
      · by_cases c3 : 3 ∣ c
        · obtain ⟨a,rfl⟩ := a3
          obtain ⟨b,rfl⟩ := b3
          obtain ⟨c,rfl⟩ := c3
          simp only [mul_comm 3 a,mul_comm 3 b,mul_comm 3 c] at sab sac sbc mixed
          have mix : Mixed a b c := by
            have h (i : ℕ) (hi : 0 < i) : vIndex (i*3) = vIndex i + 1 := by
              simpa using vIndex_mul hi 1
            unfold Mixed at mixed ⊢
            rw [h a (by omega),h b (by omega),h c (by omega)] at mixed
            omega
          simp only [S,pow_mul] at za zb zc
          exact ih a (by omega) (b:=b) (c:=c) (by omega) (by omega) (by omega) mix
            sab.reduce sac.reduce sbc.reduce (x:=x^3) (y:=y^3)
            (by rw [map_pow];exact pow_ne_zero _ hx) (by rw [map_pow];exact pow_ne_zero _ hy) za zb zc
        exact mixed_near corr hx hy c3 a3 ha bp (by omega) (by omega) sab sbc.symm zc za zb
      exact mixed_near corr hx hy b3 a3 ha cp (by omega) (by omega) sac sbc zb za zc
    by_cases b3 : 3 ∣ b
    · exact mixed_near corr hx hy a3 b3 bp cp (by omega) (by omega) sbc sac za zb zc
    by_cases c3 : 3 ∣ c
    · exact mixed_near corr hx hy a3 c3 cp bp (by omega) (by omega) sbc.symm sab za zc zb
    exact mixed (by simp [vIndex,multiplicity_eq_zero_of_not_dvd a3,
      multiplicity_eq_zero_of_not_dvd b3,multiplicity_eq_zero_of_not_dvd c3])
