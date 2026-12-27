module

public import MSW.ZBelow
public import MSW.ZCycloBase
public import MSW.ZLow
public import MSW.ZOddTeich

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZWindow
open Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y u v T Z : R} {m e : ℤ} {t i h q p : ℕ}

/-- The gap is divisible by the first power of two reaching depth one. -/
theorem gap (hm : Odd m) (he : Odd e) (me : m < e) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (ze : ZS x y e=0) (lt : t<D.e)
    (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t) :
    ∃ s r : ℕ, Odd r ∧ e=m+↑(2^s*r:ℕ) ∧ D.e < t*2^s ∧
      D.rd x^(2^s*r)=1 ∧ D.rd y^(2^s*r)=1 := by
  have eq : D.rd x^m=D.rd x^e := by
    by_contra ne
    have dv := (D.zodd_unram hm he zm ze ne).1.two
    exact lt.not_ge (et.le ((D.at_two.lo : D.π^D.e ∣ (2:R)).trans dv))
  obtain ⟨s,r,nd,es⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show (e-m).toNat ≠ 0 by omega) 2 (by decide)
  have sp : 0<s := by
    by_contra! hs
    rw [Nat.eq_zero_of_le_zero hs,pow_zero,one_mul] at es
    rw [Int.odd_iff] at hm he
    omega
  have orr := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp nd)
  have eb : e = m+↑(2^s*r:ℕ) := by omega
  have eq' : D.rd y^m=D.rd y^e := by
    have h := D.zsum zm
    rw [eq] at h
    exact add_left_cancel (h.trans (D.zsum ze).symm)
  have rx : D.rd x^(2^s*r)=1 := by
    apply mul_left_cancel₀ (zpow_ne_zero m hx)
    rw [← zpow_natCast _ (2^s*r),← zpow_add₀ hx,← eb,mul_one,eq]
  have ry : D.rd y^(2^s*r)=1 := by
    apply mul_left_cancel₀ (zpow_ne_zero m hy)
    rw [← zpow_natCast _ (2^s*r),← zpow_add₀ hy,← eb,mul_one,eq']
  obtain ⟨z,hz,ex⟩ := parameter D hx
  obtain ⟨w,_,ew⟩ := parameter D hy
  have aux (a b : R) (ha : D.rd a ≠ 0) (eb : a=D.lf (D.rd a)*(1+b))
      (ab : D.Ex (a-D.lf (D.rd a)) t) : D.Ex b t := by
    have nn : D.rd (D.lf (D.rd a)) ≠ 0 := by simpa
    have ee : a-D.lf (D.rd a)=D.lf (D.rd a)*b := by linear_combination eb
    rw [ee] at ab
    simpa using ab.div (D.at_unit nn) rfl
  have ez := aux _ _ hx ex et
  obtain ⟨l,el⟩ := ez.dvd (aux _ _ hy ew ey).lo
  refine ⟨s,r,orr,eb,?_,rx,ry⟩
  by_contra! le
  rw [el] at ew
  exact zbound D hm sp orr hx hy hz ex ew rx ry zm (by rw [← eb]; exact ze)
    ((ez.pow _).dvd (D.at_two.lo.down le))

omit [PerfectRing k 2] in
theorem coarse (ru : D.rd u = 1) (hm : Odd m) (a : R) (ra : D.rd a ≠ 0)
    (et : D.tr D.e (a*u^m-a) = D.tr D.e T)
    (hp : p=2^i) (hq : q=p*2) (eq : T^q=2*Z) :
    ∃ L, u^q = 1+2*L ∧
      D.tr D.e L * D.tr D.e a^q = D.tr D.e Z + (D.tr D.e a * D.tr D.e T)^p := by
  have ev : ∃ b : R, a*u^m = a+T+2*b := by
    obtain ⟨b,hb⟩ := D.at_two.dvd (D.same.mp et)
    exact ⟨b,by linear_combination hb⟩
  obtain ⟨b,hb⟩ := ev
  have q' : q=2^(i+1) := by rw [pow_succ,← hp,hq]
  obtain ⟨c,hc⟩ := Cyclo.two_terms a T (Nat.succ_pos i)
  rw [Nat.succ_sub_one,← hp,← q',eq] at hc
  have gg : ∃ g, (a*u^m)^q=(a+T)^q+2*2*g := by
    have e : (a*u^m)^2 = (a+T)^2+2*2*(b*(a+T)+b^2) := by rw [hb]; ring
    rw [hq,mul_comm p,pow_mul,pow_mul,e]
    obtain ⟨g,hg,_⟩ := D.odd_secant (show D.rd ((a+T)^2+2*2*(b*(a+T)+b^2)) =
        D.rd ((a+T)^2) by simp [map_ofNat,CharTwo.two_eq_zero]) p
    exact ⟨(b*(a+T)+b^2)*g, by linear_combination hg⟩
  obtain ⟨g,hg⟩ := gg
  let W := Z+(a*T)^p+2*(c+g)
  have lh : a^q*((u^q)^m-1) = 2*W := by
    rw [mul_pow,zp_comm u m q] at hg
    unfold W
    linear_combination hg+hc
  have lo : D.Lo ((u^q)^m-1) D.e := by
    apply (((D.un _).mp ra).pow q).dvd_mul_left.mp
    rw [lh]
    exact D.at_two.lo.right W
  obtain ⟨l,diff⟩ := ZCyclo.pow_close D (u:=u^q) (by rw [map_pow,ru,one_pow]) hm lo
  obtain ⟨L,hL⟩ := D.at_two.dvd l
  refine ⟨L,by linear_combination hL,?_⟩
  have hl : D.Lo (L*a^q-W) D.e := by
    apply D.at_two.cancel
    exact (diff.neg.left (a^q)).as_eq (by linear_combination a^q*hL - lh)
      |>.down (by omega)
  rw [← map_pow,← map_mul,hl.eq]
  simp [W,map_ofNat,CharTwo.two_eq_zero]

end MSW.Place.ZWindow
