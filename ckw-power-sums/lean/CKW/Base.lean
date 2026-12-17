module

public import CKW.Constants

@[expose] public section

noncomputable section
namespace CKW
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {x y : R} {m d j l t : ℕ}
variable [CharP k 3] [PerfectRing k 3]

structure Base (D : Place R k) (x y : R) (m : ℕ) : Prop where
  hx : D.rd x ≠ 0
  hy : D.rd y ≠ 0
  hm : ¬3 ∣ m
  hz : S x y m = 0

namespace Base
variable (B : Base D x y m)
def chart : Chart D where
  A := D.rd x ^ m
  B := D.rd y ^ m
  ha := pow_ne_zero _ B.hx
  hb := pow_ne_zero _ B.hy
  h := by simpa only [S,map_add,map_pow,map_zero,map_one] using congrArg D.rd B.hz
  T := D.diff x m
  U := D.diff y m
  small := D.diff_small _ _
  eqn := by unfold Place.diff;have h := B.hz;unfold S at h;linear_combination h

omit [CharP k 3] [PerfectRing k 3] in
theorem test (hj : ¬3 ∣ j) (hne : j ≠ m) (h : 1+D.rd x ^ j+D.rd y ^ j=0) :
    ∃ f : B.chart.Probe, f.x=x^j ∧ f.y=y^j ∧ f.a=D.rd x ^ j ∧ f.b=D.rd y ^ j ∧
      j ≡ m*f.N [MOD 3] ∧ j ≡ m [MOD 3^f.s] := by
  obtain ⟨s,u,hu,hn,he⟩ := pickExponent B.hm hj hne (2*D.e)
  have ax := D.approx B.hx he
  have ay := D.approx B.hy he
  have h1 : D.e*(s+1)+1 ≤ (s+1)*(2*D.e)+1+1 := by nlinarith
  have h2 : D.e*2 ≤ (s+1)*(2*D.e)+1+1 := by nlinarith
  refine ⟨⟨x^j,y^j,_,_,pow_ne_zero j B.hx,pow_ne_zero j B.hy,h,s,u,hu,hn,
    ax.down h1,?_,ay.down h1⟩,rfl,rfl,rfl,rfl,he.of_dvd (dvd_pow_self _ (by omega)),?_⟩
  · apply D.same.mp
    rw [Chart.eval,map_add,map_add,map_add (D.tr _) (1+_),map_add (D.tr _) 1,
    (ax.down h2).eq,(ay.down h2).eq]
    rfl
  change j ≡ m [MOD 3^s]
  have hle : s ≤ (s+1)*(2*D.e)+1 := by have := D.ep;nlinarith
  apply (he.of_dvd (pow_dvd_pow 3 hle)).trans
  rw [mul_add,mul_one,mul_left_comm m (3^s)]
  simp [Nat.ModEq]

omit [CharP k 3] [PerfectRing k 3] in
theorem second (hj : ¬3 ∣ j) (hne : j ≠ m) (hz : S x y j=0) :
    ∃ f : B.chart.Probe, f.val=0 ∧ j ≡ m*f.N [MOD 3] := by
  have h : 1+D.rd x ^ j+D.rd y ^ j=0 := by
    simpa only [S,map_add,map_pow,map_zero,map_one] using congrArg D.rd hz
  obtain ⟨f,hx,hy,_,_,eq,_⟩ := B.test hj hne h
  exact ⟨f,by rw [Chart.Probe.val,hx,hy];exact hz,eq⟩

theorem multiple (hd : ¬3 ∣ d) (hz : D.Lo (S x y (d*3^(l+1))) (D.e+D.cut)) :
    d ≠ m ∧ ∃ (f : B.chart.Probe) (t : ℕ), f.Multiple t l ∧
      f.x=x^d ∧ f.y=y^d ∧ f.a=D.rd x ^ d ∧ f.b=D.rd y ^ d ∧ d ≡ m*f.N [MOD 3] := by
  rw [S,pow_mul,pow_mul] at hz
  have h := D.multi_rd hz
  rw [map_pow,map_pow] at h
  have hne : d ≠ m := by
    intro e;subst d
    have H := (D.multi_ex (x:=x^m) (y:=y^m)
      (by rw [map_pow];exact B.chart.ha) (by rw [map_pow];exact B.chart.hb) hz)
    exact H.ne (by rw [← S,B.hz,zero_pow (by positivity)])
  obtain ⟨f,hx,hy,ha,hb,eq,_⟩ := B.test hd hne h
  obtain ⟨t,ht⟩ := f.make_multiple l (by rw [hx,ha,map_pow]) (by rw [hy,hb,map_pow])
    (by rw [hx,hy]; exact hz)
  exact ⟨hne,f,t,ht,hx,hy,ha,hb,eq⟩

omit [CharP k 3] [PerfectRing k 3] in
include B in
theorem power (hd : ¬3 ∣ d) (hz : S x y (d*3^(l+1))=0) :
    Base D (x^(3^(l+1))) (y^(3^(l+1))) d := by
  refine ⟨by rw [map_pow];exact pow_ne_zero _ B.hx,by rw [map_pow];exact pow_ne_zero _ B.hy,hd,?_⟩
  rw [S,mul_comm,pow_mul,pow_mul] at hz;exact hz
