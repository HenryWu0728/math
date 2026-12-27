module
public import MSW.ZLow
public import MSW.ZOddHigh
public import MSW.ZOddDigits
public import MSW.ZRaw
public import MSW.ZCycloBase

@[expose] public section
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {x y L M : R} {m e n : ℤ}

omit [CharP k 2] [PerfectRing k 2] [CharZero R] in
private theorem zmixed_subst (ex : x=D.lf (D.rd x)*(1+2*L))
    (ey : y=D.lf (D.rd y)*(1+2*M)) (z : ZS x y n=0) :
    1+D.lf (D.rd x)^n*(1+2*L)^n+D.lf (D.rd y)^n*(1+2*M)^n=0 := by
  rw [←zp_mul,←zp_mul,←ex,←ey]
  exact z

omit [CharZero R] in
private theorem zmixed_pair (hn : Even n) (zn : ZS x y n=0)
    (ux : (2:R) ∣ x-D.lf (D.rd x)) (uy : (2:R) ∣ y-D.lf (D.rd y)) :
    Cyclo.Pair D (D.lf (D.rd x)^n) (D.lf (D.rd y)^n) := by
  obtain ⟨a,b,_⟩ := D.odd_cube (D.zsum zn) (D.zeven_cyclo hn zn ux uy)
  exact ZCyclo.cyclo_pair_at D a b zn

private theorem zmixed_double (hm : Even m) (hn : Even n) (mp : m≠0) (np : n≠0) (mn : m≠n)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : ZS x y m=0) (zn : ZS x y n=0)
    (ux : (2:R) ∣ x-D.lf (D.rd x)) (uy : (2:R) ∣ y-D.lf (D.rd y)) :
    ∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1 := by
  obtain ⟨L,ex⟩ := D.odd_principal hx ux
  obtain ⟨M,ey⟩ := D.odd_principal hy uy
  obtain ⟨i,jm⟩ := even_iff_two_dvd.mp hm
  obtain ⟨j,jn⟩ := even_iff_two_dvd.mp hn
  have sq (w : R) : (1+2*w)^2=1+2*(2*H w) := by unfold H; ring
  have eq {r s : ℤ} (z : ZS x y r=0) (e : r=2*s) :
      1+D.lf (D.rd x)^r*(1+2*(2*H L))^s+D.lf (D.rd y)^r*(1+2*(2*H M))^s=0 := by
    rw [←sq,←sq,←zpow_twice,←zpow_twice,←e]
    exact D.zmixed_subst ex ey z
  obtain ⟨h,hp,u,v⟩ := ZCyclo.double_high_any (D.zmixed_pair hm zm ux uy) (D.zmixed_pair hn zn ux uy)
    (by simp [map_ofNat,CharTwo.two_eq_zero]) (by simp [map_ofNat,CharTwo.two_eq_zero])
    (by omega : i≠0) (by omega : j≠0) (by omega : i≠j) (eq zm jm) (eq zn jn)
  obtain ⟨a,b,_⟩ := D.odd_cube (D.zsum zm) (D.zeven_cyclo hm zm ux uy)
  have kill {x L : R} (ex : x=D.lf (D.rd x)*(1+2*L)) (a : (D.rd x^m)^3=1)
      (u : (1+2*(2*H L))^h=1) : x^((m.natAbs*3)*(2*h))=1 := by
    have r : (D.rd x^m.natAbs)^3=1 := by
      rw [pow_right_comm]
      apply zabs_pow_one
      rw [←zfield_comm,a]
    rw [ex,mul_pow,pow_mul,←map_pow D.lf,pow_mul (D.rd x),r,map_one,one_pow,one_mul]
    rw [Nat.mul_comm (m.natAbs*3),pow_mul,pow_mul _ 2 h,sq,u,one_pow]
  exact ⟨_,Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr mp) (by decide))
    (Nat.mul_pos (by decide) hp),kill ex a u,kill ey b v⟩

private theorem zmixed_one (hm : Odd m) (he : Odd e) (hn : Even n) (np : n≠0)
    (me : m<e) (cop : (m.natAbs.gcd e.natAbs).gcd n.natAbs=1)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : ZS x y m=0) (ze : ZS x y e=0) (zn : ZS x y n=0)
    (ux : (2:R) ∣ x-D.lf (D.rd x)) (uy : (2:R) ∣ y-D.lf (D.rd y)) :
    (∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1) ∨ (D.rd x^3=1 ∧ D.rd y^3=1) := by
  have cn := D.zeven_cyclo hn zn ux uy
  by_cases eq : D.rd x^m=D.rd x^e
  · right
    have ab := D.zsum zm
    have ed := D.zsum ze
    have rs := D.zsum zn
    have eqy : D.rd y^m=D.rd y^e := by rw [eq] at ab; exact add_left_cancel (ab.trans ed.symm)
    obtain ⟨L,ex⟩ := D.odd_principal hx ux
    obtain ⟨M,ey⟩ := D.odd_principal hy uy
    have cm : 1+D.rd x^m*D.rd y^m=0 := by
      obtain ⟨p,q,a,b,_⟩ := odd_roots ab
      have em := D.zodd_subst ex ey zm
      have ee := D.zodd_subst ex ey ze
      rw [a,b,map_pow D.lf,map_pow D.lf] at em
      rw [←eq,←eqy,a,b,map_pow D.lf,map_pow D.lf] at ee
      have t := (D.zodd_repeat_expansion (D.lf p) (D.lf q) L M hm he me em ee).1
      simp only [oddK,map_mul,map_add,map_one,map_pow,rd_lf,←a,←b,map_ofNat,
        CharTwo.two_eq_zero,zero_mul,add_zero,one_mul] at t
      obtain ⟨i,j,hi,hj,w⟩ := ZCyclo.raw (D.zmixed_pair hn zn ux uy) np (D.zmixed_subst ex ey zn)
      have en := Int.even_iff.mp hn
      simp [ZCyclo.digit,show n%2≠1 by omega] at hi hj
      have v := congrArg D.rd w
      simp only [map_add,map_mul,map_pow,D.rd_zp,map_zero,rd_lf,hi,hj,mul_one] at v
      by_cases mr : D.rd x^m=D.rd x^n
      · have ys : D.rd y^m=D.rd y^n := by rw [mr] at ab; exact add_left_cancel (ab.trans rs.symm)
        rw [mr,ys,cn]
      have det : D.rd x^m*D.rd y^n-D.rd x^n*D.rd y^m≠0 := by
        intro h
        apply mr
        linear_combination h + D.rd x^n*ab - D.rd x^m*rs
      simp only [H,map_add,map_pow] at t
      have hl : H (D.rd L)=0 := by
        apply mul_left_cancel₀ det
        unfold H
        linear_combination D.rd y^n*t-D.rd y^m*v
      have hM : H (D.rd M)=0 := by
        apply mul_left_cancel₀ det
        unfold H
        linear_combination D.rd x^m*v-D.rd x^n*t
      have f := D.zodd_digit_eq ab hm (D.zodd_subst ex ey zm)
      have f' : OddQ (D.rd L) (D.rd M) (D.rd x^m) := by
        unfold OddQ
        rw [show 1+D.rd x^m=D.rd y^m by grind]
        exact f
      exact one_cyclo ab (zpow_ne_zero _ hx) (zpow_ne_zero _ hy) f' hl hM
    obtain ⟨m₁,m₂,_⟩ := D.odd_cube ab cm
    obtain ⟨n₁,n₂,_⟩ := D.odd_cube rs cn
    have g {u : k} (a : (u^m)^3=1) (b : (u^n)^3=1) (c : u^m=u^e) : u^3=1 := by
      rw [←pow_one (u^3),←cop,pow_gcd_eq_one,pow_gcd_eq_one]
      exact ⟨⟨zabs_pow_one (by rw [←zfield_comm,a]),zabs_pow_one (by rw [←zfield_comm,←c,a])⟩,
        zabs_pow_one (by rw [←zfield_comm,b])⟩
    exact ⟨g m₁ n₁ eq,g m₂ n₂ eqy⟩
  exact Or.inl (D.zodd_high hm he hn np me x y hx hy zm ze zn eq cn)

theorem zintegral_cyclo {a b c : ℤ} (ap : a≠0) (bp : b≠0) (cp : c≠0)
    (ab : a<b) (bc : b<c) (cop : (a.natAbs.gcd b.natAbs).gcd c.natAbs = 1)
    (ev : ¬(Odd a ∧ Odd b ∧ Odd c))
    (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : ZS x y a=0) (zb : ZS x y b=0) (zc : ZS x y c=0)
    (ux : (2:R) ∣ x-D.lf (D.rd x)) (uy : (2:R) ∣ y-D.lf (D.rd y)) :
    (∃ n : ℕ, 0<n ∧ x^n=1 ∧ y^n=1) ∨ (D.rd x^3=1 ∧ D.rd y^3=1) := by
  have ac := ab.trans bc
  rcases Int.even_or_odd a with ha|ha
  · rcases Int.even_or_odd b with hb|hb
    · exact .inl (D.zmixed_double ha hb ap bp ab.ne hx hy za zb ux uy)
    rcases Int.even_or_odd c with hc|hc
    · exact .inl (D.zmixed_double ha hc ap cp ac.ne hx hy za zc ux uy)
    exact D.zmixed_one hb hc ha ap bc (by rw [Nat.gcd_comm,←Nat.gcd_assoc,cop]) hx hy zb zc za ux uy
  rcases Int.even_or_odd b with hb|hb
  · rcases Int.even_or_odd c with hc|hc
    · exact .inl (D.zmixed_double hb hc bp cp bc.ne hx hy zb zc ux uy)
    exact D.zmixed_one ha hc hb bp ac (by rw [Nat.gcd_assoc,Nat.gcd_comm c.natAbs b.natAbs,←Nat.gcd_assoc,cop])
      hx hy za zc zb ux uy
  have hc : Even c := by
    rcases Int.even_or_odd c with h|h
    · exact h
    exact (ev ⟨ha,hb,h⟩).elim
  exact D.zmixed_one ha hb hc cp ab cop hx hy za zb zc ux uy

end MSW.Place
