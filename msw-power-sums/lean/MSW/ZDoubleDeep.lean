module

public import MSW.ZDouble
public import MSW.ZRaw

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZDouble

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y u v : R} {m n : ℤ} {i q t j : ℕ}

open Double (highPower)

omit [CharP k 2] [PerfectRing k 2] in
lemma highEval (hx : x^q=D.lf (D.rd x)^q*(1+2*u)) (hy : y^q=D.lf (D.rd y)^q*(1+2*v))
    (h : ZS x y (q*m)=0) :
    1+D.lf (D.rd x)^(q*m)*(1+2*u)^m+D.lf (D.rd y)^(q*m)*(1+2*v)^m=0 := by
  unfold ZS at h
  rw [zp_nat_mul,zp_nat_mul,hx,hy,zp_mul,zp_mul,←zp_nat_mul,←zp_nat_mul] at h
  exact h

omit [CharP k 2] [PerfectRing k 2] in
lemma highKill (hx : x^q=D.lf (D.rd x)^q*(1+2*u))
    (h : (D.rd x^(q*m))^3=1) (e : (1+2*u)^j=1) :
    x^(q*m.natAbs*3*j)=1 := by
  apply Double.highKill D hx _ e
  rcases Int.eq_nat_or_neg m with ⟨m,rfl|rfl⟩
  · simpa only [Int.natAbs_natCast,←Nat.cast_mul,zpow_natCast] using h
  · simpa only [Int.natAbs_neg,Int.natAbs_natCast,mul_neg,zpow_neg,inv_pow,inv_eq_one,
      ←Nat.cast_mul,zpow_natCast] using h

variable [CharZero R]

omit [PerfectRing k 2] in
lemma highBoth (hx : D.rd x≠0) (hy : D.rd y≠0)
    (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (he : D.e<t*2^i) (mp : m≠0) (np : n≠0) (ne : m≠n)
    (zm : ZS x y (2^i*m)=0) (zn : ZS x y (2^i*n)=0)
    (cm : (D.rd x^(2^i*m))^3=1) (dm : (D.rd y^(2^i*m))^3=1)
    (cn : (D.rd x^(2^i*n))^3=1) (dn : (D.rd y^(2^i*n))^3=1) :
    ∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1 := by
  obtain ⟨u,ru,eu⟩ := highPower D hx et he
  obtain ⟨v,rv,ev⟩ := highPower D hy ey he
  have ab := ZCyclo.cyclo_pair_at D cm dm zm
  have pq := ZCyclo.cyclo_pair_at D cn dn zn
  have j : ∃ j : ℕ, 0<j ∧ (1+2*u)^j=1 ∧ (1+2*v)^j=1 := by
    apply ZCyclo.double_high_any ab pq ru rv mp np ne
    · simpa using highEval D eu ev (m:=m) (by simpa using zm)
    · simpa using highEval D eu ev (m:=n) (by simpa using zn)
  obtain ⟨r,rp,hr,hs⟩ := j
  have pos := Int.natAbs_pos.mpr mp
  refine ⟨(2^i*m.natAbs)*3*r,by positivity,highKill D eu (m:=m) ?_ hr,
    highKill D ev (m:=m) ?_ hs⟩
  · simpa using cm
  · simpa using dm

end MSW.Place.ZDouble
