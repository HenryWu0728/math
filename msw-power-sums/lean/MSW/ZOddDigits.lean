module

public import MSW.ZOddProjection
public import MSW.ZSecant

@[expose] public section

/-! # Orders of the two distinct residue pairs at signed odd indices -/
noncomputable section
namespace MSW.Place
open scoped MSW.Signed
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

theorem zfield_comm (x : k) (j : ℤ) (m : ℕ) : (x^j)^m=(x^m)^j := by
  rw [← zpow_natCast, ← zpow_natCast x, ← zpow_mul, mul_comm, zpow_mul]

theorem zabs_pow_one {a : k} {j : ℤ} (h : a^j=1) : a^j.natAbs=1 := by
  obtain ⟨m,rfl|rfl⟩ := Int.eq_nat_or_neg j
  · simpa only [zpow_natCast,Int.natAbs_natCast] using h
  simpa only [zpow_neg,zpow_natCast,inv_eq_one,Int.natAbs_neg,Int.natAbs_natCast] using h

private theorem zodd_common {n i j : ℤ} {d : ℕ}
    (cop : (n.natAbs.gcd i.natAbs).gcd j.natAbs = 1)
    {a : k} (eq : a^i = a^j) (sq : a^i = (a^n)^2) (h : (a^n)^d=1) : a^d = 1 := by
  have a₁ : (a^d)^n=1 := by rw [←zfield_comm,h]
  have a₂ : (a^d)^i=1 := by rw [←zfield_comm,sq,pow_right_comm _ 2,h,one_pow]
  have a₃ : (a^d)^j=1 := by rw [←zfield_comm,←eq,zfield_comm,a₂]
  rw [←pow_one (a^d),←cop,pow_gcd_eq_one,pow_gcd_eq_one]
  exact ⟨⟨zabs_pow_one a₁,zabs_pow_one a₂⟩,zabs_pow_one a₃⟩

variable (D : Place R k) [CharP k 2] [PerfectRing k 2]

private theorem zodd_q {x y L M : R}
    (ex : x=D.lf (D.rd x)*(1+2*L)) (ey : y=D.lf (D.rd y)*(1+2*M))
    {i : ℤ} (hi : Odd i) (z : ZS x y i=0) : OddQ (D.rd L) (D.rd M) (D.rd x ^ i) := by
  have e := D.zsum z
  unfold OddQ
  rw [show 1+D.rd x ^ i = D.rd y ^ i by grind]
  exact D.zodd_digit_eq e hi (D.zodd_subst ex ey z)

variable [CharZero R]

private theorem zodd_pattern {n i j : ℤ} (hn : Odd n) (hi : Odd i) (hj : Odd j)
    (ij : i<j) (cop : (n.natAbs.gcd i.natAbs).gcd j.natAbs = 1)
    {x y L M : R} (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (ex : x=D.lf (D.rd x)*(1+2*L)) (ey : y=D.lf (D.rd y)*(1+2*M))
    (zn : ZS x y n = 0) (zi : ZS x y i = 0) (zj : ZS x y j = 0)
    (eq : D.rd x ^ i = D.rd x ^ j) (ne : D.rd x ^ n ≠ D.rd x ^ i) :
    (D.rd x ^ 7 = 1 ∧ D.rd y ^ 7 = 1) ∨ (x^3=1 ∧ y^3=1) := by
  have ni := D.zsum zi
  have nj := D.zsum zj
  have nn := D.zsum zn
  have eqy : D.rd y ^ i = D.rd y ^ j := by rw [eq] at ni; exact add_left_cancel (ni.trans nj.symm)
  obtain ⟨p,q,px,qy,pq⟩ := odd_roots ni
  have pn : p ≠ 0 := by
    intro e
    exact zpow_ne_zero i hx (by rw [px,e]; simp)
  have qn : q ≠ 0 := by
    intro e
    exact zpow_ne_zero i hy (by rw [qy,e]; simp)
  have i0 := D.zodd_subst ex ey zi
  have j0 := D.zodd_subst ex ey zj
  rw [px,qy,map_pow D.lf,map_pow D.lf] at i0
  rw [←eq,←eqy,px,qy,map_pow D.lf,map_pow D.lf] at j0
  obtain ⟨k0,g⟩ := D.zodd_repeat_expansion (D.lf p) (D.lf q) L M hi hj ij i0 j0
  have qi := D.zodd_q ex ey hi zi
  rw [px] at qi
  obtain ⟨xp,hJ⟩ := odd_pair D pq pn qn qi (D.zodd_q ex ey hn zn) (fun t => ne (t.trans px.symm)) k0
  have yq : D.rd y ^ n = q := by rw [xp] at nn; exact add_left_cancel (nn.trans pq.symm)
  have ox {d : ℕ} (h : p^d=1) : D.rd x ^ d = 1 :=
    zodd_common cop eq (by rw [xp,px]) (by rw [xp,h])
  have oy {d : ℕ} (h : q^d=1) : D.rd y ^ d = 1 :=
    zodd_common cop eqy (by rw [yq,qy]) (by rw [yq,h])
  by_cases c : 1+p*q = 0
  · right
    obtain ⟨p3,q3,sn⟩ := D.odd_cube pq c
    have si := (D.odd_cube (show p^2+q^2=1 by grind) (by grind)).2.2
    have wn : ZS (D.lf (D.rd x)) (D.lf (D.rd y)) n = 0 := by
      unfold ZS
      rw [←D.lf_zp,←D.lf_zp,xp,yq,sn]
    have wi : ZS (D.lf (D.rd x)) (D.lf (D.rd y)) i = 0 := by
      unfold ZS
      rw [←D.lf_zp,←D.lf_zp,px,qy,si]
    obtain ⟨tx,ty⟩ := D.zodd_unique hn hi (by simp) (by simp) zn zi wn wi ne
    rw [tx,ty,←map_pow D.lf,←map_pow D.lf,ox p3,oy q3,map_one]
    exact ⟨rfl,rfl⟩
  left
  have n0 := D.zodd_subst ex ey zn
  rw [xp,yq] at n0
  obtain ⟨p7,q7⟩ := D.zodd_obstruction pq pn qn c hn n0 hJ g
  exact ⟨ox p7,oy q7⟩

/-- At depth at least one, either the three residue pairs coincide,
or the reductions have order dividing seven, or the lift is cyclotomic. -/
theorem zodd_digits {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (ab : a < b) (bc : b < c) (cop : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : ZS x y a=0) (zb : ZS x y b=0) (zc : ZS x y c=0)
    (dx : (2:R)∣x-D.lf (D.rd x)) (dy : (2:R)∣y-D.lf (D.rd y))
    (ne : ¬(D.rd x ^ a = D.rd x ^ b ∧ D.rd x ^ b = D.rd x ^ c)) :
    (D.rd x ^ 7 = 1 ∧ D.rd y ^ 7 = 1) ∨ (x^3=1 ∧ y^3=1) := by
  obtain ⟨L,ex⟩ := D.odd_principal hx dx
  obtain ⟨M,ey⟩ := D.odd_principal hy dy
  by_cases h : D.rd x ^ a = D.rd x ^ b
  · have cp : (c.natAbs.gcd a.natAbs).gcd b.natAbs=1 := by rw [Nat.gcd_assoc,Nat.gcd_comm,cop]
    exact D.zodd_pattern hc ha hb ab cp hx hy ex ey zc za zb h
      (fun eq => ne ⟨h,(eq.trans h).symm⟩)
  have t := (D.zodd_q ex ey ha za).two_roots (D.zodd_q ex ey hb zb) (D.zodd_q ex ey hc zc) h
  rcases t with t|t
  · have cp : (b.natAbs.gcd a.natAbs).gcd c.natAbs=1 := by rw [Nat.gcd_comm b.natAbs a.natAbs,cop]
    exact D.zodd_pattern hb ha hc (ab.trans bc) cp hx hy ex ey zb za zc t.symm (Ne.symm h)
  · exact D.zodd_pattern ha hb hc bc cop hx hy ex ey za zb zc t.symm h

end MSW.Place
