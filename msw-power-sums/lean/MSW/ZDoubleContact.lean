module

public import MSW.ZDoubleData

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {m d : ℤ} {i t : ℕ}
namespace ZDouble

/-- The even equation fixes the ramification index and determines the first
nonconstant digit of T^H/2 in the tangent case. -/
structure Contact (x y : R) (m d : ℤ) (i t h : ℕ) (Z : R) : Prop where
  pos : 0<h
  depth : t*(2^(i+1)*h)=D.e
  eq : (x^m-D.lf (D.rd x^m))^(2^(i+1)*h)=2*Z
  low : D.Lo (Z-D.lf (D.rd Z)) (t*2^i)
  exact : 1<h → D.Ex (Z-D.lf (D.rd Z)) (t*2^i)
  agree : 1<h → D.rd x^d = D.rd x^m ∧ D.rd y^d = D.rd y^m
  shape : ∃ s : ℕ, h=2^s ∨ (h=2^s+1 ∧ (D.rd x^m)^(2^s)=D.rd x^m)
  small : i=0 → 1<h → Even h →
    D.Lo (Z * D.lf ((D.rd x^m)^(2^(i+1)*h)+(D.rd x^m)^2) -
      D.lf ((D.rd x^m*D.rd y^m)^(2^(i+1)*h)) *
        (D.lf (1+D.rd x^m*D.rd y^m)+(x^m-D.lf (D.rd x^m)))) (2*t)

open Double

lemma contact (hm : Odd m) (hd : Odd d) (x y : R)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : ZS x y m = 0)
    (zn : ZS x y (2^(i+1)*d) = 0) (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0)
    (ht : 0<t) (et : D.Ex (x - D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t) :
    ∃ h Z, Contact D x y m d i t h Z := by
  obtain ⟨M,N,hM,hN,ne,hd₁⟩ := ZDouble.localData D hm hd hx hy et ey zm (ZDouble.evenResidue D zn)
  obtain ⟨h,c,hp,hc,hz,hg,hs⟩ := hd₁.shape hM hN ne
  have e := D.zodd_ex hm hx et
  have z : S (x^d) (y^d) (2^(i+1)*1)=0 := by
    simpa only [ZS,S,qpow,mul_one] using zn
  have u : 1+D.rd (x^d)^(2^(i+1)*1)*D.rd (y^d)^(2^(i+1)*1)≠0 := by
    simpa only [D.rd_zp,fqpow,mul_one] using nc
  obtain ⟨he,Z,eq,hz'⟩ := liftShape D z u ht e hc (h:=h) (by
    unfold S; rw [pow_one,pow_one,map_add,map_add,map_one];exact hz)
  have he' : t*2^(i+1) ≤ D.e := by
    rw [← he,← mul_assoc]
    exact Nat.le_mul_of_pos_right _ hp
  have he₂ : t*2^i ≤ D.e := (Nat.mul_le_mul_left t (Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.le_succ i))).trans he'
  have more (hh : 1<h) : D.Lo (Z*D.lf (c^(2^(i+1))) -
      (D.lf ((1+D.rd x^m*D.rd y^m)^(2^i)) + (x^m-D.lf (D.rd x^m))^(2^i))) (t*2^(i+1)) := by
    obtain ⟨ha,hb,_⟩ := hg hh
    rw [ha,hb] at hd₁
    apply nextDigit D e he' hz'
    unfold E
    rw [pow_one,pow_one,map_add,map_add,map_mul]
    exact hd₁.tangent hN
  refine ⟨h,Z,hp,he,eq,baseDigit D (x:=x^d) (y:=y^d) e ht he₂ (by rw [D.rd_zp];exact (D.zodd_ex hd hx et).lo) (by rw [D.rd_zp];exact (D.zodd_ex hd hy ey).lo) (pow_ne_zero _ hc) hz',
    fun hh => exactDigit D e ht (pow_ne_zero _ hc) (more hh),
    fun hh => ⟨(hg hh).1,(hg hh).2.1⟩,hs,?_⟩
  rintro rfl hh hev
  have hh' := more hh
  simp only [pow_zero,pow_one,pow_succ 2 0, one_mul] at hh'
  have hco := (hg hh).2.2 hev
  let a := D.rd x^m
  let b := D.rd y^m
  have ec : a^(2*h)+a^2 = c^2*(a*b)^(2*h) := by
    rw [Nat.mul_comm 2 h,pow_mul,pow_mul (a*b),← mul_pow,hco]
    rw [add_sq,CharTwo.two_eq_zero (R:=k),zero_mul,zero_mul,add_zero]
  change D.Lo (Z*D.lf (a^(2*h)+a^2) - D.lf ((a*b)^(2*h))*_) _
  rw [ec,map_mul, Nat.mul_comm 2 t]
  convert hh'.left (D.lf ((a*b)^(2*h))) using 1
  ring

end ZDouble
end MSW.Place
