module

public import MSW.ZWindowLevel
public import MSW.ZSecant

@[expose] public section

/-! Control the normalized roots at half depth and clear the odd degree
in the exponents using a finite modular inverse. -/
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZEight
open Eight
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]
variable {x y J u : R} {m : ℤ} {t : ℕ}

omit [CharP k 2] in
private theorem fourth (te : 2*t=D.e) (h : D.Lo (u-1) t) : (4:R) ∣ u^4-1 := by
  have e : (2:R) ∣ u^2-1 := by
    apply D.at_two.dvd
    rw [show u^2-1=(u-1)^2+2*(u-1) by ring]
    exact ((h.pow 2).down (by omega)).add (D.at_two.lo.right _)
  obtain ⟨v,g⟩ := e
  exact ⟨v+v^2,by rw [show u^4=(u^2)^2 by ring,show u^2=1+2*v by linear_combination g]; ring⟩

theorem principal_fourth (te : 2*t=D.e) (hm : Odd m)
    (hx : D.rd x ≠ 0) (h : D.Lo (x^m-D.lf (D.rd (x^m))) t) :
    ∃ u, x=D.lf (D.rd x)*u ∧ (4:R) ∣ u^4-1 := by
  have u : IsUnit (D.lf (D.rd x)) := (D.un _).mp (by simpa)
  obtain ⟨w,e⟩ := (show D.lf (D.rd x) ∣ x from u.dvd)
  have r : D.rd w=1 := by
    have f := congrArg D.rd e
    rw [map_mul,rd_lf] at f
    exact mul_left_cancel₀ hx (f.symm.trans (mul_one _).symm)
  refine ⟨w,e,fourth D te ?_⟩
  obtain ⟨s,g,rs⟩ := D.zodd_secant (show D.rd w=D.rd 1 by rw [r,map_one]) m
  have su : IsUnit s := (D.un _).mp (by simpa [r,zodd_cast_one hm] using
    (show D.rd w*D.rd s ≠ 0 by rw [rs,r,one_zpow,mul_one,zodd_cast_one hm]; exact one_ne_zero))
  apply su.dvd_mul_right.mp
  rw [←g,zp_one]
  have un : IsUnit (D.lf (D.rd x)^m) := (D.un _).mp (by rw [D.rd_zp,rd_lf];exact zpow_ne_zero _ hx)
  apply un.dvd_mul_left.mp
  rw [mul_sub,mul_one,←zp_mul,←e,←D.lf_zp,←D.rd_zp]
  exact h

private theorem inv2 {m : ℕ} (hm : Odd m) (n : ℕ) :
    ∃ r s : ℕ, Odd r ∧ m*r=1+2^(n+1)*s := by
  induction n with
  | zero =>
    obtain ⟨u,rfl⟩ := hm
    exact ⟨1,u,by decide,by ring⟩
  | succ n ih =>
    obtain ⟨r,s,ho,e⟩ := ih
    refine ⟨m*r*r,s+2^n*s^2,(hm.mul ho).mul ho,?_⟩
    rw [show m*(m*r*r)=(m*r)^2 by ring,e,pow_succ _ (n+1),pow_succ]
    ring

theorem indices {m e d : ℤ} (hm : Odd m) (hd : Odd d) (me : m<e) (gp : 4 ∣ e-m) :
    ∃ (g b r l : ℕ) (s w : ℤ), 0<g ∧ Odd b ∧ r=g*b ∧
      m*↑(1+84*r:ℕ)=e+4*(64*s)*g ∧ m*↑(18+84*l:ℕ)=2*d+4*(64*w) := by
  rw [Int.odd_iff] at hm hd
  let g := ((e-m)/4).toNat
  have eg : e=m+4*(g:ℤ) := by unfold g;omega
  let a := (21*m%64).toNat
  obtain ⟨b,u,hb,f⟩ := inv2 (show Odd a from Nat.odd_iff.mpr (by unfold a;omega)) 5
  change a*b=1+64*u at f
  let s := (u:ℤ)+(21*m/64)*b
  have v : 21*m*b=1+64*s := by
    have va : 21*m=(a:ℤ)+64*(21*m/64) := by unfold a;omega
    have vb : (a:ℤ)*b=1+64*u := by exact_mod_cast f
    unfold s
    linear_combination b*va + vb
  let j := ((d-9*m)/2%64).toNat
  let t := (d-9*m)/2/64
  have je : 2*(j:ℤ)=d-9*m-128*t := by unfold j t;omega
  refine ⟨g,b,g*b,j*b,s,s*j-t,by omega,hb,rfl,?_,?_⟩
  · push_cast
    linear_combination 4*(g:ℤ)*v - eg
  · push_cast
    linear_combination 4*(j:ℤ)*v + 2*je

include D in
theorem gap_pow (h : (4:R) ∣ u^4-1) (s : ℤ) (g : ℕ) :
    256*(g:R) ∣ u^(4*(64*s)*(g:ℤ))-1 := by
  obtain ⟨w,e⟩ := h
  obtain ⟨v,f⟩ := D.normalized_zpow w (64*s)
  have he : ∃ c, u^(4*(64*s))=1+256*c := by
    rw [show (4:ℤ)=↑(4:ℕ) by rfl,zp_nat_mul,show u^4=1+4*w by linear_combination e,f]
    push_cast
    exact ⟨s*(w+2*(64*(s:R)-1)*w^2+8*v),by ring⟩
  obtain ⟨c,ec⟩ := he
  obtain ⟨a,ea⟩ := D.normalized_delta c (64:R) ⟨32,by norm_num⟩ g
  rw [zp_mul_nat,ec,show (256:R)=4*64 by norm_num,ea]
  exact ⟨c+4*a,by ring⟩

theorem transfer {u v : R} (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (ex : x=D.lf (D.rd x)*u) (ey : y=D.lf (D.rd y)*v)
    (hu : (4:R) ∣ u^4-1) (hv : (4:R) ∣ v^4-1)
    {a b : ℤ} (s : ℤ) (g : ℕ) (ba : b=a+4*(64*s)*(g:ℤ))
    (rx : D.rd x^b=D.rd x^a) (ry : D.rd y^b=D.rd y^a) (z : ZS x y a=0) :
    256*(g:R) ∣ ZS x y b := by
  have term {x u : R} (hx : D.rd x ≠ 0) (ex : x=D.lf (D.rd x)*u) (hu : (4:R) ∣ u^4-1)
      (rx : D.rd x^b=D.rd x^a) : 256*(g:R) ∣ x^b-x^a := by
    have e : D.lf (D.rd x)^b=D.lf (D.rd x)^a := by rw [←D.lf_zp,←D.lf_zp,rx]
    have un : IsUnit u := isUnit_of_mul_isUnit_right (show IsUnit (D.lf (D.rd x)*u) from
      by rw [←ex]; exact (D.un x).mp hx)
    rw [ex,zp_mul,zp_mul,e,ba,zp_add un]
    convert dvd_mul_of_dvd_left (gap_pow D hu s g) (D.lf (D.rd x)^a*u^a) using 1
    ring
  rw [show ZS x y b=(x^b-x^a)+(y^b-y^a) by unfold ZS at *; linear_combination z]
  exact dvd_add (term hx ex hu rx) (term hy ey hv ry)

end MSW.Place.ZEight
