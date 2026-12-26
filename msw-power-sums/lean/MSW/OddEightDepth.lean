module

public import MSW.OddEightTrace

@[expose] public section

/-! Control the normalized roots at half depth and clear the odd degree
in the exponents using a finite modular inverse. -/
noncomputable section
namespace MSW.Place.Eight
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]
variable {x y J u : R} {t m : ℕ}

omit [CharP k 2] in
private theorem fourth (te : 2*t=D.e) (h : D.Lo (u-1) t) : (4:R) ∣ u^4-1 := by
  have e : (2:R) ∣ u^2-1 := by
    apply D.at_two.dvd
    rw [show u^2-1=(u-1)^2+2*(u-1) by ring]
    exact ((h.pow 2).down (by omega)).add (D.at_two.lo.right _)
  obtain ⟨v,g⟩ := e
  exact ⟨v+v^2,by rw [show u^4=(u^2)^2 by ring,show u^2=1+2*v by linear_combination g]; ring⟩

omit [CharP k 2] in
theorem root_depth (te : 2*t=D.e) (prod : x*y*J=1)
    (a : D.rd x^7=1) (b : D.rd y^7=1)
    (hx : D.Lo (x-D.lf (D.rd x)) t) (hy : D.Lo (y-D.lf (D.rd y)) t) :
    (4:R) ∣ (x^3*J)^28-1 ∧ (4:R) ∣ (y^3*J)^28-1 ∧ (4:R) ∣ J^28-1 := by
  have rx : D.tr t x^7=1 := by rw [hx.eq,←map_pow,←map_pow,a,map_one,map_one]
  have ry : D.tr t y^7=1 := by rw [hy.eq,←map_pow,←map_pow,b,map_one,map_one]
  have jr : D.tr t J^7=1 := by
    have f := congrArg (fun u => D.tr t u^7) prod
    simpa only [map_mul,mul_pow,rx,ry,map_one,one_pow,one_mul] using f
  have power (u : R) (e : D.tr t u^7=1) : (4:R) ∣ u^28-1 := by
    rw [show (28:ℕ)=7*4 by decide,pow_mul]
    apply fourth D te
    exact D.same.mp (by rw [map_pow,e,map_one])
  exact ⟨power _ (by rw [map_mul,mul_pow,map_pow,pow_right_comm,rx,jr,one_pow,one_mul]),
    power _ (by rw [map_mul,mul_pow,map_pow,pow_right_comm,ry,jr,one_pow,one_mul]),power _ jr⟩

theorem other_depth [PerfectRing k 2] (te : 2*t=D.e)
    (z : 1+x+y=0) (h : D.Lo (x-D.lf (D.rd x)) t) :
    D.Lo (y-D.lf (D.rd y)) t := by
  have r := congrArg D.rd z
  rw [map_add,map_add,map_one,map_zero] at r
  obtain ⟨c,e,_⟩ := D.odd_carry (show D.rd x+D.rd y=1 by grind)
  rw [show y-D.lf (D.rd y) = -(x-D.lf (D.rd x))-2*c by linear_combination z-e]
  exact h.neg.sub ((D.at_two.lo.right _).down (by omega))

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
  obtain ⟨s,g,rs⟩ := D.odd_secant (show D.rd w=D.rd 1 by rw [r,map_one]) m
  have su : IsUnit s := (D.un _).mp (by simpa [r,odd_cast_one hm] using
    (show D.rd w*D.rd s ≠ 0 by rw [rs,r,one_pow,mul_one,odd_cast_one hm]; exact one_ne_zero))
  apply su.dvd_mul_right.mp
  rw [←g,one_pow]
  apply (u.pow m).dvd_mul_left.mp
  rw [mul_sub,mul_one,←mul_pow,←e,←map_pow D.lf,←map_pow D.rd]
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

theorem indices {m e d : ℕ} (hm : Odd m) (hd : Odd d) (me : m<e) (gp : 4 ∣ e-m) :
    ∃ g b r s l : ℕ, 0<g ∧ Odd b ∧ r=g*b ∧
      m*(1+84*r)=e+4*(64*s)*g ∧ m*(18+84*l)=2*d+4*(64*(9*m+s*((d+127*(9*m))/2))) := by
  obtain ⟨g,eg⟩ := gp
  obtain ⟨b,s,hb,f⟩ := inv2 ((by decide : Odd 21).mul hm) 5
  change 21*m*b=1+64*s at f
  let j := (d+127*(9*m))/2
  have je : 2*j=d+127*(9*m) := by
    unfold j
    obtain ⟨p,hp⟩ := hm
    obtain ⟨q,hq⟩ := hd
    omega
  refine ⟨g,b,g*b,s,j*b,by omega,hb,rfl,?_,?_⟩
  · have eq : e=m+4*g := by omega
    rw [eq,show m*(1+84*(g*b))=m+4*g*(21*m*b) by ring,f]
    ring
  · change m*(18+84*(j*b))=2*d+4*(64*(9*m+s*j))
    rw [show m*(18+84*(j*b))=18*m+4*j*(21*m*b) by ring,f]
    rw [show 18*m+4*j*(1+64*s)=18*m+2*(2*j)+256*(s*j) by ring,je]
    ring

include D in
theorem gap_pow (h : (4:R) ∣ u^4-1) (s g : ℕ) :
    256*(g:R) ∣ u^(4*(64*s)*g)-1 := by
  obtain ⟨w,e⟩ := h
  obtain ⟨v,f⟩ := D.normalized_pow w (64*s)
  have he : ∃ c, u^(4*(64*s))=1+256*c := by
    rw [pow_mul,show u^4=1+4*w by linear_combination e,f]
    push_cast
    exact ⟨s*(w+2*(64*(s:R)-1)*w^2+8*v),by ring⟩
  obtain ⟨c,ec⟩ := he
  obtain ⟨a,ea⟩ := D.normalized_delta c (64:R) ⟨32,by norm_num⟩ g
  rw [pow_mul,ec,show (256:R)=4*64 by norm_num,ea]
  exact ⟨c+4*a,by ring⟩

theorem transfer {u v : R} (ex : x=D.lf (D.rd x)*u) (ey : y=D.lf (D.rd y)*v)
    (hu : (4:R) ∣ u^4-1) (hv : (4:R) ∣ v^4-1)
    {a b : ℕ} (s g : ℕ) (ba : b=a+4*(64*s)*g)
    (rx : D.rd x^b=D.rd x^a) (ry : D.rd y^b=D.rd y^a) (z : S x y a=0) :
    256*(g:R) ∣ S x y b := by
  have term {x u : R} (ex : x=D.lf (D.rd x)*u) (hu : (4:R) ∣ u^4-1)
      (rx : D.rd x^b=D.rd x^a) : 256*(g:R) ∣ x^b-x^a := by
    have e : D.lf (D.rd x)^b=D.lf (D.rd x)^a := by rw [←map_pow,←map_pow D.lf,rx]
    rw [ex,mul_pow,mul_pow,e,ba,pow_add]
    convert dvd_mul_of_dvd_left (gap_pow D hu s g) (D.lf (D.rd x)^a*u^a) using 1
    ring
  rw [show S x y b=(x^b-x^a)+(y^b-y^a) by unfold S at *; linear_combination z]
  exact dvd_add (term ex hu rx) (term ey hv ry)

end MSW.Place.Eight
