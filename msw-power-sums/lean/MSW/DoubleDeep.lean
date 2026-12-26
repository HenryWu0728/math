module

public import MSW.Double
public import MSW.BelowCycloDouble

@[expose] public section
noncomputable section
namespace MSW.Place.Double

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y u v : R} {i m n q t j : ℕ}

omit [PerfectRing k 2] in
lemma highPower (hx : D.rd x≠0) (et : D.Ex (x-D.lf (D.rd x)) t)
    (he : D.e<t*2^i) :
    ∃ u : R, D.rd u=0 ∧ x^(2^i)=D.lf (D.rd x)^(2^i)*(1+2*u) := by
  obtain ⟨z,hz,hx'⟩ := Below.parameter D hx
  have ed : x-D.lf (D.rd x)=D.lf (D.rd x)*z := by linear_combination hx'
  have ez : D.Ex z t := by
    simpa using et.div (D.at_unit (show D.rd (D.lf (D.rd x)) ≠ 0 by simpa)) ed
  have nd : ¬ z^(2^i) ∣ (2:R) := fun h => he.not_ge
    (D.at_two.le (((ez.pow (2^i)).lo : D.π^(t*2^i) ∣ _).trans h))
  obtain ⟨u,hu,eu⟩ := Below.deep D (m:=1) hz nd 1
  rw [mul_one,mul_one] at eu
  refine ⟨u,hu,?_⟩
  conv_lhs => rw [hx',mul_pow,eu]

omit [CharP k 2] [PerfectRing k 2] in
lemma highEval (hx : x^q=D.lf (D.rd x)^q*(1+2*u)) (hy : y^q=D.lf (D.rd y)^q*(1+2*v))
    (h : S x y (q*m)=0) :
    1+D.lf (D.rd x)^(q*m)*(1+2*u)^m+D.lf (D.rd y)^(q*m)*(1+2*v)^m=0 := by
  unfold S at h
  rw [pow_mul,pow_mul,hx,hy,mul_pow,mul_pow,←pow_mul,←pow_mul] at h
  exact h

omit [CharP k 2] [PerfectRing k 2] in
lemma highKill (hx : x^q=D.lf (D.rd x)^q*(1+2*u))
    (h : (D.rd x^(q*m))^3=1) (e : (1+2*u)^j=1) :
    x^((q*m)*3*j)=1 := by
  rw [pow_mul,pow_mul,pow_mul,hx,mul_pow,mul_pow,mul_pow,← pow_mul (D.lf _) q m,
    ←map_pow D.lf,←map_pow D.lf,h,map_one,one_pow,pow_right_comm _ 3 j,
    pow_right_comm _ m j,e,one_pow,one_pow,one_mul]

variable [CharZero R]

omit [PerfectRing k 2] in
lemma highBoth (hx : D.rd x≠0) (hy : D.rd y≠0)
    (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (he : D.e<t*2^i) (mp : 0<m) (np : 0<n) (ne : m≠n)
    (zm : S x y (2^i*m)=0) (zn : S x y (2^i*n)=0)
    (cm : (D.rd x^(2^i*m))^3=1) (dm : (D.rd y^(2^i*m))^3=1)
    (cn : (D.rd x^(2^i*n))^3=1) (dn : (D.rd y^(2^i*n))^3=1) :
    ∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1 := by
  obtain ⟨u,ru,eu⟩ := highPower D hx et he
  obtain ⟨v,rv,ev⟩ := highPower D hy ey he
  have ab := Cyclo.cyclo_pair_at D cm dm zm
  have pq := Cyclo.cyclo_pair_at D cn dn zn
  have j : ∃ j : ℕ, 0<j ∧ (1+2*u)^j=1 ∧ (1+2*v)^j=1 := by
    rcases ne.lt_or_gt with lt|lt
    · exact Cyclo.double_high_any ab pq ru rv mp lt (highEval D eu ev zm) (highEval D eu ev zn)
    · exact Cyclo.double_high_any pq ab ru rv np lt (highEval D eu ev zn) (highEval D eu ev zm)
  obtain ⟨r,rp,hr,hs⟩ := j
  exact ⟨(2^i*m)*3*r,by positivity,highKill D eu cm hr, highKill D ev dm hs⟩

end MSW.Place.Double
