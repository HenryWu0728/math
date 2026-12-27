module

public import CKW.ProfileDLevel
public import CKW.ProfileDigit

@[expose] public section
noncomputable section
namespace CKW.Profile
open scoped Classical
variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]
variable {D : Place R F} [CharP F 3] [PerfectRing F 3]
variable {m d e j l r n h s u : ℕ} {x y : R} {z : F}

/- Choose a probe retaining its first nonzero ternary digit. -/
omit [CharP F 3] [PerfectRing F 3] in
private theorem test_digit (B : Base D x y m) (hj : ¬3 ∣ j) (hne : j ≠ m)
    (h : 1+D.rd x ^ j+D.rd y ^ j=0) :
    ∃ f : B.chart.Probe, f.x=x^j ∧ f.y=y^j ∧ f.a=D.rd x ^ j ∧ f.b=D.rd y ^ j ∧
      Digit m j f.s f.u := by
  obtain ⟨s,u,hu,hn,he⟩ := pickExponent B.hm hj hne (2*D.e)
  have ax := D.approx B.hx he
  have ay := D.approx B.hy he
  have h1 : D.e*(s+1)+1 ≤ (s+1)*(2*D.e)+1+1 := by nlinarith
  have h2 : D.e*2 ≤ (s+1)*(2*D.e)+1+1 := by nlinarith
  have hle : s+1 ≤ (s+1)*(2*D.e)+1 := by have := D.ep;nlinarith
  refine ⟨⟨x^j,y^j,_,_,pow_ne_zero j B.hx,pow_ne_zero j B.hy,h,s,u,hu,hn,
    ax.down h1,?_,ay.down h1⟩,rfl,rfl,rfl,rfl,hu,he.of_dvd (pow_dvd_pow 3 hle)⟩
  apply D.same.mp
  rw [Chart.eval,map_add,map_add,map_add (D.tr _) (1+_),map_add (D.tr _) 1,
    (ax.down h2).eq,(ay.down h2).eq]
  rfl

omit [CharP F 3] [PerfectRing F 3] in
private theorem explicit (B : Base D x y m) (f : B.chart.Probe) (l : ℕ)
    (ha : f.a = D.rd x ^ j) (hb : f.b = D.rd y ^ j) :
    f.order = order m j f.s (D.rd x) ∧
    f.Z0 l = constant m j f.s f.u l (D.rd x) (D.rd y) := by
  constructor
  · simp only [Chart.Probe.order,Chart.jump,Base.chart,order,ha]; rfl
  · simp only [Chart.Probe.Z0,Chart.Probe.lc,Chart.Probe.dx,Chart.Probe.dy,
      Chart.Probe.N,Base.chart,constant,lead,ha,hb]; rfl

private theorem prepare (B : Base D x y m) (hd : ¬3 ∣ d) (hn : 0<n)
    (zd : D.Lo (S x y (d*3^(l+1))) (D.e+n)) :
    d ≠ m ∧ 1+D.rd x^d+D.rd y^d=0 ∧ ∃ (f : B.chart.Probe) (t : ℕ),
      f.Level t l ∧ Digit m d f.s f.u ∧ f.order = order m d f.s (D.rd x) ∧
      f.Z0 l = constant m d f.s f.u l (D.rd x) (D.rd y) ∧
      D.Lo (1+f.x^(3^(l+1))+f.y^(3^(l+1))) (D.e+n) := by
  rw [S,pow_mul,pow_mul] at zd
  have hz := zd.down (show D.e+1 ≤ D.e+n by omega)
  have h := D.profile_rd hz
  rw [map_pow,map_pow] at h
  have hne : d ≠ m := by
    intro e;subst d
    have H := D.profile_ex (x:=x^m) (y:=y^m)
      (by rw [map_pow];exact B.chart.ha) (by rw [map_pow];exact B.chart.hb) hz
    exact H.ne (by rw [← S,B.hz,zero_pow (by positivity)])
  obtain ⟨f,hx,hy,ha,hb,digit⟩ := test_digit B hd hne h
  obtain ⟨t,ht⟩ := f.make_level l (by rw [hx,ha,map_pow]) (by rw [hy,hb,map_pow])
    (by rw [hx,hy]; exact hz)
  obtain ⟨ho,hc⟩ := explicit B f l ha hb
  exact ⟨hne,h,f,t,ht,digit,ho,hc,by rw [hx,hy];exact zd⟩

/-- Every success at integral depth n above the valuation of three passes
the finite residue test and has normalized excess at most 1/(3h). -/
theorem upper (B : Base D x y m) (hd : ¬3∣d) (he : ¬3∣e) (hr : 0<r) (hn : 0<n)
    (zd : D.Lo (S x y (d*3^(l+1))) (D.e+n))
    (ze : D.Lo (S x y (e*3^(l+r+1))) (D.e+n)) :
    ∃ (h : ℕ) (z : F), Entry m d e l r (D.rd x) (D.rd y) h z ∧ (3*h)*n ≤ D.e := by
  obtain ⟨dm,sd,f,t,mf,df,of',cf,hf⟩ := prepare B hd hn zd
  obtain ⟨em,se,g,v,mg,dg,og,cg,hg⟩ := prepare B he hn ze
  obtain ⟨-,eq⟩ := mf.align mg
  have ha : f.order = 3^r*g.order := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<3^(l+1) by positivity)
    rw [eq,show l+r+1=r+(l+1) by omega,pow_add 3 r (l+1)]
    ring
  obtain ⟨Z,hZ⟩ := mf.ratio
  have hv := mf.value hZ (hf.down (by omega))
  rw [eq] at hZ
  have hv' := mg.value hZ (hg.down (by omega))
  refine ⟨f.order,D.rd Z,⟨dm,em,B.hx,B.hy,B.chart.h,sd,se,
    f.s,f.u,g.s,g.u,df,dg,of',by rw [ha,og],hv.trans cf,hv'.trans cg⟩,?_⟩
  have bound : n ≤ t*3^l := by
    by_contra! high
    exact mf.depth_limit mg (by omega) (hf.down (by omega)) (hg.down (by omega))
  calc
    _ ≤ (3*f.order)*(t*3^l) := Nat.mul_le_mul_left _ bound
    _ = D.e := by rw [mf.he,pow_succ];ring

omit [PerfectRing F 3] in
private theorem selected (B : Base D x y m) (hj : ¬3∣j) (hne : j ≠ m)
    (hs : 1+D.rd x^j+D.rd y^j=0) (dig : Digit m j s u) (l : ℕ) :
    ∃ f : B.chart.Probe, f.x=x^j ∧ f.y=y^j ∧ f.order=order m j s (D.rd x) ∧
      f.Z0 l=constant m j s u l (D.rd x) (D.rd y) := by
  obtain ⟨f,hx,hy,ha,hb,digit⟩ := test_digit B hj hne hs
  obtain ⟨ho,hc⟩ := explicit B f l ha hb
  obtain ⟨he,hu⟩ := Digit.unique F B.hm digit dig
  subst s
  refine ⟨f,hx,hy,ho,hc.trans ?_⟩
  simp only [constant,lead,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,hu]

/-- An entry and the indicated ramified parameter realize the bound. -/
theorem lower (B : Base D x y m) (hd : ¬3∣d) (he : ¬3∣e) (hr : 0<r)
    (p : Entry m d e l r (D.rd x) (D.rd y) h z) (hz : z ≠ 0)
    (eq : B.chart.T^(h*3^(l+1))=3*D.lf z) :
    ∃ n : ℕ, D.e=(3*h)*n ∧ D.Lo (S x y (d*3^(l+1))) (D.e+n) ∧
      D.Lo (S x y (e*3^(l+r+1))) (D.e+n) := by
  obtain ⟨s,u,s',u',hdig,edig,hdord,heord,hconst,econst⟩ := p.test
  obtain ⟨f,hx,hy,hfo,hfc⟩ := selected B hd p.dm p.sd hdig l
  obtain ⟨g,hx',hy',hgo,hgc⟩ := selected B he p.em p.se edig (l+r)
  have hf : f.order = h := hfo.trans hdord.symm
  have hg : h*3^(l+1) = g.order*3^(l+r+1) := by
    rw [heord,hgo,show l+r+1=r+(l+1) by omega,pow_add 3 r (l+1)]
    ring
  have H : D.Ex (B.chart.T^(h*3^(l+1))) D.e := by
    rw [eq]
    exact D.at_three.mul (D.at_unit (x:=D.lf z) (by simpa using hz))
  have hp : 0<h := hf ▸ f.ord_pos
  obtain ⟨t,ht⟩ := D.at_some (show B.chart.T ≠ 0 from
    fun ht ↦ H.ne (by rw [ht,zero_pow (by positivity)]))
  have eT := H.unique (ht.pow (h*3^(l+1)))
  have mf : f.Level t l := ⟨ht,by rw [eT,hf,mul_assoc]⟩
  have mg : g.Level t (l+r) := ⟨ht,by rw [eT,hg,mul_assoc]⟩
  have hn : 0<t*3^l := by have := mf.tp; positivity
  refine ⟨t*3^l,by rw [eT,pow_succ];ring,?_,?_⟩
  · rw [S,pow_mul,pow_mul,←hx,←hy]
    rw [←hf] at eq
    exact (mf.constant eq hn le_rfl).mpr (by rw [hfc,←hconst])
  · rw [S,pow_mul,pow_mul,←hx',←hy']
    rw [hg] at eq
    have hle := Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show l ≤ l+r from (show l < l+r by omega).le))
    exact (mg.constant eq hn hle).mpr (by rw [hgc,←econst])

end CKW.Profile
