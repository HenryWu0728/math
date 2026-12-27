module
public import MSW.ZLow

@[expose] public section
noncomputable section
namespace MSW.Place.ZDouble
open scoped MSW.Signed
open Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {x y T : R} {m d : ℤ} {t i h : ℕ}

omit [IsDomain R] in
lemma qpow (x : R) (i : ℕ) (n : ℤ) : x^(2^i*n) = (x^n)^(2^i) := by
  rw [mul_comm]
  simpa using zp_mul_nat x n (2^i)

lemma fqpow (x : k) (i : ℕ) (n : ℤ) : x^(2^i*n) = (x^n)^(2^i) := by
  rw [mul_comm,zpow_mul]
  simpa using zpow_natCast (x^n) (2^i)

variable (D : Place R k) [CharP k 2] [PerfectRing k 2]

omit [PerfectRing k 2] in
lemma evenResidue (zn : ZS x y (2^i*d) = 0) : D.rd x^d+D.rd y^d=1 := by
  apply (iterateFrobenius k 2 i).injective
  change (D.rd x ^ d + D.rd y ^ d)^(2^i) = (1:k)^(2^i)
  rw [add_pow_expChar_pow,one_pow,←fqpow,←fqpow,D.zsum zn]

omit [CharP k 2] [PerfectRing k 2] in
/-- Modulo 2, a principal unit has period dividing 2^e. Choose distinct
positive representatives for the two odd indices in this quotient. -/
private lemma shift (hm : Odd m) (hd : Odd d) :
    ∃ M N : ℕ, Odd M ∧ Odd N ∧ N ≠ M ∧
      ∀ u : R, D.rd u = 1 →
        D.tr D.e (u^m) = (D.tr D.e u)^M ∧ D.tr D.e (u^d) = (D.tr D.e u)^N := by
  let q : ℕ := 2^D.e
  have qp : 0 < q := by unfold q; positivity
  have ev : Even q := Even.pow_of_ne_zero (by decide : Even 2) D.ep.ne'
  have aux (n : ℤ) (hn : Odd n) (l : ℕ) :
      ∃ N : ℕ, Odd N ∧ l < N ∧ ∀ u : R, D.rd u=1 → D.tr D.e (u^n)=(D.tr D.e u)^N := by
    let j := l+n.natAbs+1
    have gt : l < n + ↑(q*j) := by
      have := Nat.le_mul_of_pos_left j qp
      unfold j at *
      omega
    obtain ⟨N,en⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + ↑(q*j) by omega)
    refine ⟨N,?_,by omega,?_⟩
    · have hh := hn.add_even (show Even ((q*j:ℕ):ℤ) by exact_mod_cast ev.mul_right j)
      rw [en] at hh
      exact_mod_cast hh
    intro u ru
    have hu : (D.tr D.e u)^q = 1 := by
      have low : D.Lo (u-1) 1 := D.small (by rw [map_sub,ru,map_one,sub_self])
      have he := ((low.pow q).down (show D.e ≤ 1*q by
        rw [one_mul]; exact (Nat.lt_two_pow_self).le)).vanish
      unfold q at he
      rw [map_pow,map_sub,map_one,sub_pow_expChar_pow,one_pow,sub_eq_zero] at he
      exact he
    rw [← map_pow,← zp_nat u N,← en,zp_add ((D.un u).mp (by rw [ru]; exact one_ne_zero)),
      zp_nat,map_mul,map_pow,pow_mul,hu,one_pow,mul_one]
  obtain ⟨M,hM,_,eM⟩ := aux m hm 0
  obtain ⟨N,hN,lt,eN⟩ := aux d hd M
  exact ⟨M,N,hM,hN,lt.ne',fun u ru ↦ ⟨eM u ru,eN u ru⟩⟩

private lemma principal {M N : ℕ} (hm : Odd M) (hx : D.rd x ≠ 0) (et : D.Ex T t)
    (ex : D.Ex (x-D.lf (D.rd x)) t)
    (em : D.tr D.e (x^m-D.lf (D.rd x^m)) = D.tr D.e T)
    (s : ∀ u : R, D.rd u=1 →
      D.tr D.e (u^m)=(D.tr D.e u)^M ∧ D.tr D.e (u^d)=(D.tr D.e u)^N) :
    ∃ u, Linear u (D.tr D.e T) (D.C ((D.rd x^m)⁻¹)) ∧
      D.tr D.e (x^m)=D.C (D.rd x^m)*u^M ∧ D.tr D.e (x^d)=D.C (D.rd x^d)*u^N := by
  obtain ⟨z,hz,ez⟩ := Below.parameter D hx
  let u := 1+z
  have ru : D.rd u=1 := by simp [u,hz]
  have tr (n : ℤ) : D.tr D.e (x^n) = D.C (D.rd x^n)*D.tr D.e (u^n) := by
    conv_lhs => rw [ez,zp_mul,← D.lf_zp,map_mul,D.to_co le_rfl]
  obtain ⟨e,g⟩ := s u ru
  have a := tr m
  have b := tr d
  rw [e] at a
  rw [g] at b
  refine ⟨D.tr D.e u,linear hm ?_ ?_,a,b⟩
  · have hu : IsUnit (D.lf (D.rd x)) := (D.un _).mp (by simpa)
    have dz : D.Lo (u-1) t := hu.dvd_mul_left.mp
      (by rw [mul_sub,mul_one,show D.lf (D.rd x)*u=x from ez.symm]; exact ex.lo)
    rw [←map_one (D.tr D.e),←map_sub]
    exact map_dvd _ (et.dvd dz)
  · rw [← em,map_sub,D.to_co le_rfl,a,mul_sub,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (zpow_ne_zero m hx),map_one,one_mul]
    ring

lemma localData (hm : Odd m) (hd : Odd d) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (ex : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (zm : ZS x y m = 0) (rd : D.rd x^d+D.rd y^d=1) :
    ∃ M N : ℕ, Odd M ∧ Odd N ∧ N ≠ M ∧
      LocalData D (D.tr D.e (x^m-D.lf (D.rd x^m))) (D.rd x^m) (D.rd y^m) (D.rd x^d)
      (D.rd y^d) (D.tr D.e (x^d)) (D.tr D.e (y^d)) M N := by
  obtain ⟨M,N,hM,hN,ne,s⟩ := shift D hm hd
  have et := D.zodd_ex hm hx ex
  obtain ⟨u,hu,eu,fu⟩ := principal D hM hx et ex rfl s
  have e : 1 + D.tr D.e (x^m)+D.tr D.e (y^m) = 0 := by
    simpa only [ZS,map_add,map_one,map_zero] using congrArg (D.tr D.e) zm
  have r := D.zsum zm
  have eq : D.tr D.e (y^m-D.lf (D.rd y^m)) = D.tr D.e (x^m-D.lf (D.rd x^m)) := by
    have h : D.C (D.rd x^m) + D.C (D.rd y^m) = 1 := by rw [← map_add,r,map_one]
    rw [map_sub,map_sub,D.to_co le_rfl,D.to_co le_rfl]
    change D.tr D.e (y^m) - D.C (D.rd y^m) = D.tr D.e (x^m)-D.C (D.rd x^m)
    grind
  obtain ⟨v,hv,ev,fv⟩ := principal D hM hy et ey eq s
  exact ⟨M,N,hM,hN,ne,r,rd,zpow_ne_zero _ hx,zpow_ne_zero _ hy,u,v,hu,hv,fu,fv,by rw [← eu,← ev];exact e⟩

end MSW.Place.ZDouble
