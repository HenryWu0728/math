module

public import CKW.Probe

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical
namespace Probe
variable {p} (f : Probe p)

lemma expr {n : ℕ} (hn : n ≤ D.e) :
    D.tr n f.x = D.co hn f.a * (1+D.tr n p.T*D.co hn p.A⁻¹)^f.N ∧
    D.tr n f.y = D.co hn f.b * (1-D.tr n p.T*D.co hn p.B⁻¹)^f.N := by
  have h : D.tr n p.U = -D.tr n p.T := by
    have h0 := congrArg (D.tr n) p.rel
    rw [map_add,map_neg,(p.p_ex.lo.down hn).vanish] at h0
    linear_combination h0
  constructor
  · rw [(f.ax.down (hn.trans f.bound)).eq]
    simp only [map_mul,map_pow,map_add,map_one,z,N,D.to_co hn]
  · rw [(f.ay.down (hn.trans f.bound)).eq]
    simp only [map_mul,map_pow,map_add,map_one,w,N,D.to_co hn,h,neg_mul,sub_eq_add_neg]

def dx := (f.N:k)*f.a*p.A⁻¹
def dy := -((f.N:k)*f.b*p.B⁻¹)

theorem linear {n : ℕ} (ht : D.Lo p.T t) (hn : n ≤ D.e) (hn' : n ≤ t*2) :
    D.tr n f.x = D.co hn f.a + D.tr n p.T * D.co hn f.dx ∧
    D.tr n f.y = D.co hn f.b + D.tr n p.T * D.co hn f.dy := by
  have hz : D.tr n p.T ^ 2 = 0 := by rw [← map_pow]; exact ((ht.pow _).down hn').vanish
  obtain ⟨h1,h2⟩ := f.expr hn
  constructor
  · obtain ⟨r,hr⟩ := pow_first (D.tr n p.T * D.co hn p.A⁻¹) f.N
    rw [h1,hr,mul_pow,hz,dx,map_mul,map_mul,map_natCast];ring
  · obtain ⟨r,hr⟩ := pow_first (-(D.tr n p.T * D.co hn p.B⁻¹)) f.N
    rw [h2,sub_eq_add_neg,hr,neg_sq,mul_pow,hz,dy,map_neg,map_mul,map_mul,map_natCast]; ring

omit [CharP k 3] [PerfectRing k 3] in
theorem nn [CharP k 3] : (f.N:k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 f.N).mp f.hn

omit [CharP k 3] [PerfectRing k 3] in
theorem det (ha : f.a ≠ p.A) : f.a*p.A⁻¹-f.b*p.B⁻¹ ≠ 0 := by
  have := p.ha; have := p.hb
  intro e
  field_simp at e
  apply ha; apply sub_eq_zero.mp
  linear_combination f.a*p.h - p.A*f.h - e

theorem diff_pair (ht : D.Ex p.T t) (he : t < D.e) (ha : f.a ≠ p.A) :
    f.dx+f.dy ≠ 0 ∧ D.tr (t+1) f.val = D.tr (t+1) (p.T * D.lf (f.dx+f.dy)) ∧
    D.Ex f.val t := by
  have hn : f.dx+f.dy ≠ 0 := by
    rw [dx,dy,mul_assoc,mul_assoc,← sub_eq_add_neg,← mul_sub]
    exact mul_ne_zero f.nn (f.det ha)
  have tp := ht.le p.small
  obtain ⟨x,y⟩ := f.linear ht.lo he (by omega)
  have eq : D.tr (t+1) f.val = D.tr (t+1) (p.T * D.lf (f.dx+f.dy)) := by
    rw [val,map_add,map_add,map_one,x,y,map_mul,D.to_co he,map_add]
    have h := congrArg (D.co he) f.h
    rw [map_add,map_add,map_one,map_zero] at h
    linear_combination h
  exact ⟨hn,eq,(ht.mul (D.at_unit (by simpa : D.rd (D.lf (f.dx+f.dy)) ≠ 0))).of_tr eq.symm
    (by omega)⟩

omit [PerfectRing k 3] in
theorem n_res (hs : f.s=0) : (f.N:k) = -1 ∧ ∃ l : ℕ, f.N=2+3*l := by
  have hu : ¬3 ∣ f.u := f.hu
  have hn : ¬3 ∣ f.N := f.hn
  have eq : f.N = 1+f.u := by simp [N,hs]
  have e : f.N=2+3*(f.N/3) := by omega
  have h3 : (3:k)=0 := by exact CharP.cast_eq_zero k 3
  refine ⟨?_,_,e⟩
  rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,h3]
  linear_combination h3

omit [PerfectRing k 3] in
theorem n_one (hs : 0 < f.s) : (f.N:k) = 1 := by
  have h3 : (3:k)=0 := by exact CharP.cast_eq_zero k 3
  simp [N,h3,zero_pow hs.ne']

theorem quadratic {n : ℕ} (ht : D.Lo p.T t) (hn : n ≤ D.e) (hn' : n ≤ t*3)
    (hp : 0 < n) (hs : f.s=0) (ha : f.a=p.A) :
    D.tr n f.x = D.co hn p.A - D.tr n p.T + D.co hn p.A⁻¹ * D.tr n p.T^2 ∧
    D.tr n f.y = D.co hn p.B + D.tr n p.T + D.co hn p.B⁻¹ * D.tr n p.T^2 := by
  have hz : D.tr n p.T ^ 3 = 0 := by rw [← map_pow]; exact ((ht.pow _).down hn').vanish
  have := D.third_char hp hn
  have aux (z : D.Layer n) (h : z^3=0) : (1+z)^f.N = 1-z+z^2 := by
    obtain ⟨l,hl⟩ := (f.n_res hs).2
    have e : (1+z)^3 = 1 := by rw [add_pow_char _ _ 3,one_pow,h,add_zero]
    rw [hl,pow_add,pow_mul,e,one_pow]
    have h3 : (3:D.Layer n)=0 := by exact CharP.cast_eq_zero _ 3
    linear_combination z*h3
  obtain ⟨x,y⟩ := f.expr hn
  have ia : D.co hn p.A * D.co hn p.A⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ p.ha,map_one]
  have ib : D.co hn p.B * D.co hn p.B⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ p.hb,map_one]
  constructor
  · rw [x,ha,aux _ (by rw [mul_pow,hz,zero_mul])]
    linear_combination (D.tr n p.T^2*D.co hn p.A⁻¹-D.tr n p.T)*ia
  · rw [y,f.agree ha,sub_eq_add_neg,aux _ (by rw [neg_pow,mul_pow,hz,zero_mul,mul_zero])]
    linear_combination (D.tr n p.T^2*D.co hn p.B⁻¹+D.tr n p.T)*ib

theorem quad_ex (ht : D.Ex p.T t) (he : 2*t < D.e) (hs : f.s=0) (ha : f.a=p.A) :
    D.tr (t*2+1) f.val = D.tr (t*2+1) (p.T^2*D.lf (-(p.A*p.B)⁻¹)) ∧
    D.Ex f.val (t*2) := by
  have tp := ht.le p.small
  have hn : t*2+1 ≤ D.e := by omega
  obtain ⟨x,y⟩ := f.quadratic ht.lo hn (by omega) (by omega) hs ha
  have hr : D.tr (t*2+1) f.val = D.tr (t*2+1) (p.T^2*D.lf (-(p.A*p.B)⁻¹)) := by
    rw [val,map_add,map_add,map_one,x,y,map_mul (D.tr _),map_pow (D.tr _),
      D.to_co hn,← p.inv_sum,map_add]
    have h := congrArg (D.co hn) p.h
    rw [map_add,map_add,map_one,map_zero] at h
    linear_combination h
  have h0 : D.rd (D.lf (-(p.A*p.B)⁻¹)) ≠ 0 := by simp [p.ha,p.hb]
  exact ⟨hr,((ht.pow 2).mul (D.at_unit h0)).of_tr hr.symm (by omega)⟩
