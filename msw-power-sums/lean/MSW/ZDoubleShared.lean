module

public import MSW.ZDoubleShallow

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZDouble
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T Z W : R} {m d n : ℤ} {i t h j g : ℕ}

omit [PerfectRing k 2] in
lemma shiftOdd (hm : Odd m) (hx : D.rd x ≠ 0) (ht : 0<t)
    (et : D.Ex (x-D.lf (D.rd x)) t) (hh : 0<h) (he : t*h=D.e)
    (hz : (x-D.lf (D.rd x))^h=2*Z) (zs : D.Lo (Z-D.lf (D.rd Z)) t) :
    ∃ W, (x^m-D.lf (D.rd x^m))^h=2*W ∧ D.Lo (W-D.lf (D.rd W)) t := by
  have te : t ≤ D.e := by rw [← he]; exact Nat.le_mul_of_pos_right _ hh
  obtain ⟨b,hb,hr,hl⟩ := exactOdd D hm hx ht et te
  refine ⟨Z*b^h,by rw [hb,mul_pow,hz,mul_assoc],?_⟩
  rw [← hr] at hl
  apply D.same.mp
  rw [map_mul,map_pow,zs.eq,hl.eq,map_mul D.rd,map_pow D.rd,map_mul D.lf,map_pow D.lf,
    map_mul,map_pow]

lemma shared (hm : Odd m) (hd : Odd d) (hn : Odd n) (lt : d < n)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zd : ZS x y (2^(i+1)*d)=0) (zn : ZS x y (2^(i+1)*n)=0)
    (ht : 0<t) (ex : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (H : Contact D x y m d i t h Z) [CharZero R] : h = 1 := by
  have hp := H.pos
  by_contra ne
  have hh : 2 ≤ h := by omega
  let q := 2^(i+1)
  have he : t*q*h=D.e := by rw [mul_assoc]; exact H.depth
  have h₂ : t*q+t*q ≤ D.e := by
    have := Nat.mul_le_mul_left (t*q) hh
    omega
  have tp : 0<t*q := Nat.mul_pos ht (by unfold q; positivity)
  have te : t*q<D.e := by omega
  have hn' : D.rd (x^q) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hx
  have hf : ∃ s : ℕ, h=2^s ∨ (h=2^s+1 ∧ (D.rd (x^q)^d)^(2^s)=D.rd (x^q)^d) := by
    obtain ⟨s,hs⟩ := H.shape
    rw [map_pow,← ZCyclo.field_comm _ d q,(H.agree hh).1]
    refine ⟨s,hs.imp_right fun h' => ⟨h'.1,?_⟩⟩
    rw [pow_right_comm,h'.2]
  have exq := Double.frobeniusExact D ex te
  have eyq := Double.frobeniusExact D ey te
  obtain ⟨V,hv,hl⟩ := D.zodd_slope hd hn lt (x^q) (y^q) hn'
    (by rw [map_pow];exact pow_ne_zero _ hy)
    (by simpa only [ZS,qpow,zp_comm,q] using zd) (by simpa only [ZS,qpow,zp_comm,q] using zn)
    hh tp he exq eyq hf
  obtain ⟨W,hw,hW⟩ := shiftOdd D hm hn' tp exq hp he hv hl
  let T := x^m-D.lf (D.rd x^m)
  let U := (x^q)^m-D.lf (D.rd (x^q)^m)
  have e : D.Ex U (t*q) := D.zodd_ex hm hn' exq
  have hh' : D.Lo (T^q-U) D.e := by
    apply D.same.mp
    unfold T U q
    rw [map_pow D.rd,← ZCyclo.field_comm,← zp_comm, map_pow D.lf,
      map_pow,map_sub,sub_pow_expChar_pow,map_sub,map_pow,map_pow]
  obtain ⟨b,hb⟩ := e.dvd (hh'.down te.le)
  have hl' : D.Lo b (t*q) := e.cancel ((hh'.down h₂).as_eq hb)
  have hz : Z=W*(1+b)^h := by
    apply mul_left_cancel₀ D.at_two.ne
    rw [← mul_assoc,← hw,← mul_pow,← H.eq,Nat.mul_comm (2^(i+1)) h,pow_mul,pow_right_comm]
    change (T^q)^h=(U*(1+b))^h
    rw [show T^q=U*(1+b) by linear_combination hb]
  have hs : D.Lo (Z-D.lf (D.rd Z)) (t*q) := by
    rw [hz,map_mul D.rd,map_pow D.rd,map_add,map_one,hl'.red tp,add_zero,one_pow,mul_one]
    apply D.same.mp
    rw [map_mul,map_pow,map_add,hl'.vanish,map_one,add_zero,one_pow,mul_one,hW.eq]
  have hlt : t*2^i<t*q := by
    apply Nat.mul_lt_mul_of_pos_left _ ht
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i)
  exact hlt.not_ge ((H.exact hh).le hs)

end MSW.Place.ZDouble
