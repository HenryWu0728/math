module

public import CKW.Chart

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {t s b i : ℕ}

omit [CharP k 3] [PerfectRing k 3] in
theorem slope_pow {v : R} (hv : D.Lo (1+v) (D.e-t)) (he : 2*t ≤ D.e)
    (hi : 0 < i) : D.tr D.e v ^ (3^i) = -1 := by
  have he' : D.tr D.e (1+v) ^ (3^i) = 0 := by
    rw [← map_pow]
    have hl : 2 ≤ 3^i := le_trans (by decide : 2 ≤ 3^1)
      (Nat.pow_le_pow_right (by decide) hi)
    exact ((hv.pow _).down (by nlinarith [Nat.sub_add_cancel (show t ≤ D.e by omega)])).vanish
  rw [map_add,map_one,add_pow_expChar_pow,one_pow] at he'
  linear_combination he'

omit [CharP k 3] [PerfectRing k 3] in
theorem simple1 {a : k} (ha : a ≠ 0) (v : R)
    (b : ℕ) (hi : i ≤ s) :
    ∃ u : R, D.lf a * cell s b i (p.T*v*D.lf a⁻¹) = 3^(s-i) * p.T^(3^i) * u ∧
      ∃ r : R, u = (D.lf a+p.T*v) * (v*D.lf a⁻¹)^(3^i)*b + p.T^(3^i)*r := by
  let q := 3^i
  let z := p.T*v*D.lf a⁻¹
  let c := v*D.lf a⁻¹
  have hz : z^q = p.T^q*c^q := by unfold z c; rw [mul_assoc,mul_pow]
  have hal : D.lf a * (1+z) = D.lf a + p.T*v := by
    unfold z; rw [mul_add,mul_one,mul_left_comm (D.lf a),D.lf_cancel ha,mul_one]
  obtain ⟨r,h⟩ := cell_expansion b hi z
  refine ⟨(D.lf a+p.T*v)*c^q*(b+(p.T^q*c^q)*r),?_,
    (D.lf a+p.T*v)*(c^q)^2*r,?_⟩
  · change D.lf a * cell s b i z = _
    rw [h, hz, ← hal]; unfold q;ring
  · unfold q c; ring

theorem higher {v : R} (hv : p.U = p.T*v) (hl : D.Lo (1+v) (D.e-t))
    (ht : D.Lo p.T t) (he : 2*t ≤ D.e) (hi : 0 < i) (his : i ≤ s) (b : ℕ) :
    ∃ u : R, p.term s b i = 3^(s-i)*p.T^(3^i)*u ∧
      ∀ {n : ℕ} (hn : n ≤ D.e), n ≤ t*3^i →
      D.tr n u = (b : D.Layer n) * (D.co hn ((p.A*p.B)⁻¹ ^ (3^i))) *
        (D.co hn (p.A^(3^i)-p.A)-D.tr n p.T) := by
  obtain ⟨u,hu,r,hr⟩ := p.simple1 p.ha 1 b his
  obtain ⟨w,hw,l,hh⟩ := p.simple1 p.hb v b his
  simp only [mul_one,one_mul] at hu hr
  refine ⟨u+w,?_,?_⟩
  · rw [term,z,Chart.w,hv,hu,hw]; ring
  intro n hn hn'
  have heq : (D.tr n v)^(3^i) = -1 := by
    have h : D.tr D.e (v^(3^i)) = D.tr D.e (-1) := by
      rw [map_pow,map_neg,map_one,slope_pow hl he hi]
    have h' := ((D.same.mp h).down hn).eq
    simpa only [map_pow,map_neg,map_one] using h'
  have zero : D.tr n p.T ^ (3^i) = 0 := by
    rw [← map_pow]; exact ((ht.pow _).down hn').vanish
  have heq' : D.tr n (p.T*v) = -D.tr n p.T := by
    have H : D.Lo (p.T*v - -p.T) D.e := by
      rw [show p.T*v - -p.T = p.T*(1+v) by ring]
      exact (ht.mul hl).down (by omega)
    rw [(H.down hn).eq,map_neg]
  have h1 : p.A * (p.A⁻¹)^(3^i) - p.B * (p.B⁻¹)^(3^i) =
      (p.A*p.B)⁻¹^(3^i) * (p.A^(3^i)-p.A) := by
    have hp : 1+p.A^(3^i)+p.B^(3^i)=0 := by
      simpa only [map_one,map_add,map_zero,iterateFrobenius_def] using
        congrArg (iterateFrobenius k 3 i) p.h
    rw [inv_pow,inv_pow,inv_pow,mul_pow]
    have := p.ha; have := p.hb
    field_simp
    linear_combination p.A * hp - p.A^(3^i) * p.h
  have h2 : (p.A⁻¹)^(3^i) + (p.B⁻¹)^(3^i) = -((p.A*p.B)⁻¹^(3^i)) := by
    have hp : 1+p.A^(3^i)+p.B^(3^i)=0 := by
      simpa only [map_one,map_add,map_zero,iterateFrobenius_def] using
        congrArg (iterateFrobenius k 3 i) p.h
    rw [inv_pow,inv_pow,inv_pow,mul_pow]
    have := p.ha; have := p.hb
    field_simp
    linear_combination hp
  have c1 := congrArg (D.co hn) h1
  have c2 := congrArg (D.co hn) h2
  simp only [map_sub,map_mul,map_add,map_pow,map_neg] at c1 c2
  rw [hr,hh]
  simp only [map_add,map_mul,map_pow,map_natCast,zero,zero_mul,add_zero,
    mul_pow,heq,map_sub, D.to_co hn]
  rw [← map_mul,heq']
  linear_combination (b : D.Layer n)*c1 + (b : D.Layer n)*D.tr n p.T*c2

end CKW.Chart
