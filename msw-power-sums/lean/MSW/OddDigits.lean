module

public import MSW.OddProjection

@[expose] public section

/-! The two possible orders for normalized zeros with distinct residue pairs. -/
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

private theorem odd_common {n i j d : ℕ} (cop : (n.gcd i).gcd j = 1)
    {a : k} (eq : a^i = a^j) (sq : a^i = (a^n)^2) (h : (a^n)^d=1) : a^d = 1 := by
  have a₁ : (a^d)^n=1 := by rw [pow_right_comm,h]
  have a₂ : (a^d)^i=1 := by rw [pow_right_comm,sq,pow_right_comm _ 2,h,one_pow]
  have a₃ : (a^d)^j=1 := by rw [pow_right_comm,←eq,←pow_right_comm,a₂]
  simpa only [cop,pow_one] using pow_gcd_eq_one.mpr ⟨pow_gcd_eq_one.mpr ⟨a₁,a₂⟩,a₃⟩

variable (D : Place R k) [CharP k 2]

theorem odd_cube {p q : k} (pq : p+q=1) (c : 1+p*q=0) :
    p^3=1 ∧ q^3=1 ∧ 1+D.lf p+D.lf q=0 := by
  have p3 : p^3=1 := by grind
  have q3 : q^3=1 := by grind
  have lp : D.lf p ≠ 1 := by
    intro h
    have e := congrArg D.rd h
    rw [rd_lf,map_one] at e
    grind
  refine ⟨p3,q3,?_⟩
  rw [show q=p^2 by grind, map_pow]
  apply mul_left_cancel₀ (sub_ne_zero.mpr lp)
  have h : D.lf p ^ 3 = 1 := by rw [←map_pow,p3,map_one]
  linear_combination h

omit [CharP k 2] in
theorem odd_subst {x y L M : R}
    (ex : x=D.lf (D.rd x)*(1+2*L)) (ey : y=D.lf (D.rd y)*(1+2*M))
    {i : ℕ} (z : S x y i = 0) :
    1+D.lf (D.rd x ^ i)*(1+2*L)^i+D.lf (D.rd y ^ i)*(1+2*M)^i = 0 := by
  unfold S at z
  rw [ex,ey,mul_pow,mul_pow] at z
  rw [map_pow,map_pow]
  exact z

variable [PerfectRing k 2]

private theorem odd_q {x y L M : R}
    (ex : x=D.lf (D.rd x)*(1+2*L)) (ey : y=D.lf (D.rd y)*(1+2*M))
    {i : ℕ} (hi : Odd i) (z : S x y i=0) : OddQ (D.rd L) (D.rd M) (D.rd x ^ i) := by
  have e := D.odd_sum z
  unfold OddQ
  rw [show 1+D.rd x ^ i = D.rd y ^ i by grind]
  exact D.odd_digit_eq e hi (D.odd_subst ex ey z)

variable [CharZero R]

private theorem odd_pattern {n i j : ℕ} (hn : Odd n) (hi : Odd i) (hj : Odd j)
    (ij : i<j) (cop : (n.gcd i).gcd j = 1)
    {x y L M : R} (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (ex : x=D.lf (D.rd x)*(1+2*L)) (ey : y=D.lf (D.rd y)*(1+2*M))
    (zn : S x y n = 0) (zi : S x y i = 0) (zj : S x y j = 0)
    (eq : D.rd x ^ i = D.rd x ^ j) (ne : D.rd x ^ n ≠ D.rd x ^ i) :
    (D.rd x ^ 7 = 1 ∧ D.rd y ^ 7 = 1) ∨ (x^3=1 ∧ y^3=1) := by
  have ni := D.odd_sum zi
  have nj := D.odd_sum zj
  have nn := D.odd_sum zn
  have eqy : D.rd y ^ i = D.rd y ^ j := by rw [eq] at ni; exact add_left_cancel (ni.trans nj.symm)
  obtain ⟨p,q,px,qy,pq⟩ := odd_roots ni
  have pn : p ≠ 0 := by
    intro e
    exact pow_ne_zero i hx (by rw [px,e]; simp)
  have qn : q ≠ 0 := by
    intro e
    exact pow_ne_zero i hy (by rw [qy,e]; simp)
  have i0 := D.odd_subst ex ey zi
  have j0 := D.odd_subst ex ey zj
  rw [px,qy,map_pow D.lf,map_pow D.lf] at i0
  rw [←eq,←eqy,px,qy,map_pow D.lf,map_pow D.lf] at j0
  obtain ⟨k0,g⟩ := D.odd_repeat_expansion (D.lf p) (D.lf q) L M hi hj ij i0 j0
  have qi := D.odd_q ex ey hi zi
  rw [px] at qi
  obtain ⟨xp,hJ⟩ := odd_pair D pq pn qn qi (D.odd_q ex ey hn zn) (fun t => ne (t.trans px.symm)) k0
  have yq : D.rd y ^ n = q := by rw [xp] at nn; exact add_left_cancel (nn.trans pq.symm)
  have ox {d : ℕ} (h : p^d=1) : D.rd x ^ d = 1 :=
    odd_common cop eq (by rw [xp,px]) (by rw [xp,h])
  have oy {d : ℕ} (h : q^d=1) : D.rd y ^ d = 1 :=
    odd_common cop eqy (by rw [yq,qy]) (by rw [yq,h])
  by_cases c : 1+p*q = 0
  · right
    obtain ⟨p3,q3,sn⟩ := D.odd_cube pq c
    have si := (D.odd_cube (show p^2+q^2=1 by grind) (by grind)).2.2
    have wn : S (D.lf (D.rd x)) (D.lf (D.rd y)) n = 0 := by
      unfold S
      rw [←map_pow D.lf,←map_pow D.lf,xp,yq,sn]
    have wi : S (D.lf (D.rd x)) (D.lf (D.rd y)) i = 0 := by
      unfold S
      rw [←map_pow D.lf,←map_pow D.lf,px,qy,si]
    obtain ⟨tx,ty⟩ := D.odd_unique hn hi (by simp) (by simp) zn zi wn wi ne
    rw [tx,ty,←map_pow D.lf,←map_pow D.lf,ox p3,oy q3,map_one]
    exact ⟨rfl,rfl⟩
  left
  have n0 := D.odd_subst ex ey zn
  rw [xp,yq] at n0
  obtain ⟨p7,q7⟩ := D.odd_obstruction pq pn qn c hn n0 hJ g
  exact ⟨ox p7,oy q7⟩

/-- At depth at least one, either the three residue pairs coincide,
or the reductions have order dividing seven, or the lift is cyclotomic. -/
theorem odd_digits {a b c : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (ab : a < b) (bc : b < c) (cop : (a.gcd b).gcd c=1)
    (x y : R) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : S x y a=0) (zb : S x y b=0) (zc : S x y c=0)
    (dx : (2:R)∣x-D.lf (D.rd x)) (dy : (2:R)∣y-D.lf (D.rd y))
    (ne : ¬(D.rd x ^ a = D.rd x ^ b ∧ D.rd x ^ b = D.rd x ^ c)) :
    (D.rd x ^ 7 = 1 ∧ D.rd y ^ 7 = 1) ∨ (x^3=1 ∧ y^3=1) := by
  obtain ⟨L,ex⟩ := D.odd_principal hx dx
  obtain ⟨M,ey⟩ := D.odd_principal hy dy
  by_cases h : D.rd x ^ a = D.rd x ^ b
  · have cp : (c.gcd a).gcd b=1 := by rw [Nat.gcd_assoc,Nat.gcd_comm,cop]
    exact D.odd_pattern hc ha hb ab cp hx hy ex ey zc za zb h
      (fun eq => ne ⟨h,(eq.trans h).symm⟩)
  have t := (D.odd_q ex ey ha za).two_roots (D.odd_q ex ey hb zb) (D.odd_q ex ey hc zc) h
  rcases t with t|t
  · have cp : (b.gcd a).gcd c=1 := by rw [Nat.gcd_comm b a,cop]
    exact D.odd_pattern hb ha hc (ab.trans bc) cp hx hy ex ey zb za zc t.symm (Ne.symm h)
  · exact D.odd_pattern ha hb hc bc cop hx hy ex ey za zb zc t.symm h

end MSW.Place
