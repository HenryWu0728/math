module

public import MSW.OddEightTable

@[expose] public section

/-! Extract the quadratic from the even equation. Its root cannot satisfy
the linear remainder of the odd equation. -/
noncomputable section
namespace MSW.Place.Eight
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]
variable {z d a b c : R}

theorem quadratic (g : Cubic a b c z) (rz : D.rd z=0)
    {v : R} (e : 2*v=d*(d-1))
    (h : (32:R) ∣ P a b c+d*Q a b c+v*T a b c) : (32:R) ∣ quad z d := by
  obtain ⟨u,p,f,hp⟩ := g.certP d
  obtain ⟨w,q,i,hq⟩ := g.certQ d
  obtain ⟨y,t,j,ht⟩ := g.certT d
  obtain ⟨s,hs⟩ := h
  let U := (1+2*u+z*p)+d*(0+2*w+z*q)+v*(0+2*y+z*t)
  have un : IsUnit U := (D.un _).mp (by simp [U,rz,map_ofNat,CharTwo.two_eq_zero])
  apply un.dvd_mul_right.mp
  refine ⟨s-f-d*i-v*j-(v+d+d*z),?_⟩
  unfold U
  linear_combination hs-hp-d*hq-v*ht+8*e

include D in
private theorem nonsplit (h : (32:R) ∣ quad z d) : ¬ (2:R) ∣ z := by
  rintro ⟨t,rfl⟩
  obtain ⟨s,e⟩ := h
  unfold quad at e
  have f : 1 = 2*(t^2+t+8*d*t-d-8*s) := by
    apply mul_left_cancel₀ D.at_two.ne
    linear_combination -e
  have g := congrArg D.rd f
  simp [map_ofNat,CharTwo.two_eq_zero] at g

omit [CharP k 2] [IsDomain R] in
private theorem quad_square (h : (32:R) ∣ quad z d) : (2:R) ∣ z^2 := by
  obtain ⟨s,e⟩ := h
  unfold quad at e
  exact ⟨16*s-(1+8*d)*z+1+2*d,by linear_combination e⟩

omit [CharP k 2] [IsDomain R] in
private theorem weighted (h : (32:R) ∣ quad z d) (u v w : R) :
    (128:R) ∣ quad z d*(4*u+2*z^2*v+z^4*w) := by
  obtain ⟨s,e⟩ := quad_square h
  obtain ⟨t,f⟩ := h
  rw [f,show z^4=(z^2)^2 by ring,e]
  exact ⟨t*(u+s*v+s^2*w),by ring⟩

def constant (d r : R) := 4+5*d+6*d^2+(1+4*d^2)*r
def linear (d r : R) := 2+5*d+4*d^2+5*r

omit [CharP k 2] in
private theorem remainder [CharZero R] (g : Cubic a b c z) (h : (32:R) ∣ quad z d)
    {r : R} (p : (128:R) ∣ 2*A a b c+r*B a b c) :
    (8:R) ∣ constant d r+z*linear d r := by
  obtain ⟨u,v,w,f,e⟩ := g.certA d
  obtain ⟨i,j,l,t,b'⟩ := g.certB d
  obtain ⟨s,es⟩ := weighted h u v w
  obtain ⟨m,em⟩ := weighted h i j l
  obtain ⟨k,ek⟩ := p
  refine ⟨k-s-f-r*(m+t),?_⟩
  apply mul_left_cancel₀ (by norm_num : (16:R) ≠ 0)
  unfold constant linear
  linear_combination ek-e-r*b'-es-r*em

variable [PerfectRing k 2]

private theorem coefficients {x y : R} (hz : D.rd z=0) (nz : ¬ (2:R) ∣ z)
    (n : ℕ) (hx : D.Unram x) (hy : D.Unram y) (h : (2:R)^n ∣ x+z*y) :
    (2:R)^n ∣ x ∧ (2:R)^n ∣ y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have t := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans h
    have s := Lo.red (D.at_two.lo.trans t) D.ep
    have rx : D.rd x=0 := by simpa [hz] using s
    have dx : (2:R) ∣ x := by simpa [rx] using hx.two
    have ry : D.rd y=0 := by
      by_contra ne
      apply nz
      apply ((D.un _).mp ne).dvd_mul_right.mp
      simpa using dvd_sub t dx
    have dy : (2:R) ∣ y := by simpa [ry] using hy.two
    obtain ⟨u,rfl⟩ := dx
    obtain ⟨v,rfl⟩ := dy
    rw [show 2*u+z*(2*v)=2*(u+z*v) by ring,pow_succ',mul_dvd_mul_iff_left D.at_two.ne] at h
    obtain ⟨cu,cv⟩ := ih hx.half hy.half h
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left _ cu,mul_dvd_mul_left _ cv⟩

omit [PerfectRing k 2] in
include D in
private theorem incompatible (d : ℕ) (r : R) (c : (8:R) ∣ constant d r)
    (l : (8:R) ∣ linear d r) : False := by
  obtain ⟨x,hx⟩ := c
  obtain ⟨y,hy⟩ := l
  unfold constant at hx
  unfold linear at hy
  let s := 5*x-(1+4*(d:R)^2)*y
  have e : 18+20*(d:R)+18*d^2-20*d^3-16*d^4=8*s := by
    unfold s
    linear_combination 5*hx-(1+4*(d:R)^2)*hy
  have bad (u : R) (f : 1+2*u=0) : False := by
    have g := congrArg D.rd f
    simp [map_ofNat,CharTwo.two_eq_zero] at g
  rcases Nat.even_or_odd d with ⟨i,hi⟩|⟨i,hi⟩
  · rw [hi] at e
    push_cast at e
    apply bad (4+10*(i:R)+18*i^2-40*i^3-64*i^4-2*s)
    apply mul_left_cancel₀ D.at_two.ne
    linear_combination e
  · rw [hi] at e
    push_cast at e
    apply bad (2-17*(i:R)-69*i^2-84*i^3-32*i^4-s)
    apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne D.at_two.ne)
    linear_combination e

omit [CharP k 2] [PerfectRing k 2] in
private theorem unramNat (n : ℕ) : D.Unram (n:R) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact Teich.zero.unram
  | succ n ih => rw [Nat.cast_succ]; exact ih.add Teich.one.unram

theorem obstruction [CharZero R] (g : Cubic a b c z) (hz : D.rd z=0)
    (d r : ℕ) (h : (32:R) ∣ quad z d)
    (p : (128:R) ∣ 2*A a b c+((r:R)-1)*B a b c) : False := by
  have ud := unramNat D d
  have ur := (unramNat D r).sub Teich.one.unram
  have uc : D.Unram (constant d ((r:R)-1)) := by
    unfold constant
    exact (((unramNat D 4).add ((unramNat D 5).mul ud)).add
      ((unramNat D 6).mul (ud.pow 2))).add
        ((Teich.one.unram.add ((unramNat D 4).mul (ud.pow 2))).mul ur)
  have ul : D.Unram (linear d ((r:R)-1)) := by
    unfold linear
    exact ((Teich.two.unram.add ((unramNat D 5).mul ud)).add
      ((unramNat D 4).mul (ud.pow 2))).add ((unramNat D 5).mul ur)
  have f := coefficients D hz (nonsplit D h) 3 uc ul (by norm_num; exact remainder g h p)
  norm_num at f
  exact incompatible D d _ f.1 f.2

end MSW.Place.Eight
