module

public import MSW.ZDoubleContact
public import MSW.ZSlope
public import MSW.ZCycloLow

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZDouble

open Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T : R} {m d : ℤ} {t : ℕ}

omit [PerfectRing k 2] in
lemma exactOdd (hm : Odd m) (hx : D.rd x ≠ 0) (ht : 0<t)
    (et : D.Ex (x-D.lf (D.rd x)) t) (te : t ≤ D.e) :
    ∃ b : R, x^m-D.lf (D.rd x^m) = (x-D.lf (D.rd x))*b ∧
      D.rd b = (D.rd x)^(m-1) ∧ D.Lo (b-D.lf ((D.rd x)^(m-1))) t := by
  let a := D.lf (D.rd x)
  have ha : IsUnit a := (D.un _).mp (by simpa [a])
  obtain ⟨z,hz⟩ := ha.dvd (a:=x-a)
  have ez : D.Lo z t := ha.dvd_mul_left.mp (by rw [← hz];exact et.lo)
  obtain ⟨w,hw⟩ := D.zfirst (ez.red ht) m
  have hpow : a * a^(m-1) = a^m := by
    rw [show a * a^(m-1) = a^(1:ℤ)*a^(m-1) by simp [show a^(1:ℤ)=a by simpa using zp_nat a 1],
      ← zp_add ha,show 1+(m-1)=m by ring]
  refine ⟨a^(m-1)*((m:R)+z*w),?_,?_,?_⟩
  · rw [D.lf_zp]
    change x^m-a^m=(x-a)*_
    rw [hz,show x=a*(1+z) by linear_combination hz,zp_mul,hw]
    conv_rhs => rw [mul_assoc, ← mul_assoc z, mul_comm z (a^(m-1)), mul_assoc, ← mul_assoc a,
      hpow]
    ring
  · simp [a,D.rd_zp,zodd_cast_one hm,ez.red ht]
  · rw [D.lf_zp]
    have h₂ : (2:R) ∣ (m:R)-1 := by
      obtain ⟨u,rfl⟩ := hm
      exact ⟨u,by push_cast;ring⟩
    have hL : D.Lo ((m:R)-1) t := by
      exact ((show D.Lo ((m:R)-1) D.e from D.at_two.lo.trans h₂).down te)
    convert (hL.add (ez.right w)).left (a^(m-1)) using 1
    unfold a;ring

variable {Z : R} {i h : ℕ}

omit [PerfectRing k 2] in
lemma baseTransfer (hm : Odd m) (hx : D.rd x ≠ 0) (ht : 0<t)
    (et : D.Ex (x-D.lf (D.rd x)) t) (hh : 0<h) (he : t*(2^(i+1)*h)=D.e)
    (hz : (x^m-D.lf (D.rd x^m))^(2^(i+1)*h)=2*Z)
    (zs : D.Lo (Z-D.lf (D.rd Z)) (t*2^i)) :
    ∃ W, (x-D.lf (D.rd x))^(2^(i+1)*h)=2*W ∧ D.Lo (W-D.lf (D.rd W)) (t*2^i) := by
  have te : t*2^i ≤ D.e := by
    rw [← he]
    apply Nat.mul_le_mul_left
    rw [pow_succ]
    have := Nat.le_mul_of_pos_right (2^i*2) hh
    omega
  obtain ⟨b,hb,hr,hl⟩ := ZDouble.exactOdd D hm hx ht et ((Nat.le_mul_of_pos_right _ (by positivity)).trans te)
  obtain ⟨W,hw⟩ := D.at_two.dvd ((et.pow (2^(i+1)*h)).lo.down he.ge)
  have eq : Z=W*b^(2^(i+1)*h) := by
    apply mul_left_cancel₀ D.at_two.ne
    rw [← mul_assoc,← hw,← mul_pow,← hb,hz]
  refine ⟨W,hw,?_⟩
  have hu : D.rd b ^ (2^(i+1)*h) ≠ 0 := by rw [hr];exact pow_ne_zero _ (zpow_ne_zero _ hx)
  apply coeff D hu (by positivity) te
  refine ⟨D.rd Z,?_⟩
  apply D.same.mp
  rw [← zs.eq,eq,map_mul,map_mul]
  rw [← hr] at hl
  rw [pow_succ,mul_assoc (2^i),map_pow D.lf, pow_mul b, pow_mul (D.lf _),
    map_pow (D.tr _) _ (2*h), map_pow (D.tr _) _ (2*h), (lowPower D ht te hl).eq]

end MSW.Place.ZDouble
