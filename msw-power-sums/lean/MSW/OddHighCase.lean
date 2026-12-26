module

public import MSW.OddHighField

@[expose] public section

/-! The incompatible orders and the Frobenius interchange. -/
noncomputable section
namespace MSW.Place
variable {k : Type*} [Field k]

/-- If the n-th powers have order three and are reciprocal, the product
loses its last factor of three in the order. -/
private theorem smaller_order {α β : k} {n j : ℕ}
    (r3 : (α^n)^3=1) (rn : α^n ≠ 1) (cy : α^n*β^n=1)
    (a : α^(3*j)=1) (b : β^(3*j)=1) : (α*β)^j=1 := by
  let d := n.gcd (3*j)
  have w : (α*β)^d=1 :=
    pow_gcd_eq_one.mpr ⟨by rw [mul_pow,cy],by rw [mul_pow,a,b,one_mul]⟩
  have u : (α^d)^3=1 := by
    rw [pow_right_comm,←pow_mul,show 3*d=(3*n).gcd (3*(3*j)) by rw [Nat.gcd_mul_left]]
    apply pow_gcd_eq_one.mpr
    constructor
    · rw [mul_comm,pow_mul,r3]
    · rw [mul_comm,pow_mul,a,one_pow]
  have v : α^d ≠ 1 := by
    intro e
    exact rn (orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr e).trans (Nat.gcd_dvd_left _ _)))
  obtain ⟨i,hi⟩ := (show d ∣ 3*j from Nat.gcd_dvd_right _ _)
  rw [hi,pow_mul] at a
  have dd := orderOf_dvd_iff_pow_eq_one.mpr a
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [orderOf_eq_prime u v] at dd
  obtain ⟨m,rfl⟩ := dd
  rw [show j=d*m by apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3); rw [hi]; ring,pow_mul,w,one_pow]

variable [CharP k 2]
variable {x y l m a e r s i j h t : k}

set_option maxHeartbeats 1000000 in
private theorem incompatible (rs : r+s=1) (cy : 1+r*s=0)
    (ha : OddQ x y a) (lx : x=s*t+r*t^2) (ly : y=r*t+s*t^2)
    (ht : t^9+t^6+1=0) : a^63=1 ∧ (1+a)^63=1 ∧ (a*(1+a))^21 ≠ 1 := by
  unfold OddQ at ha
  subst x y
  have ax : a^63=1 := by grind (ringSteps:=400000)
  have bx : (1+a)^63=1 := by grind (ringSteps:=400000)
  exact ⟨ax,bx,by grind (ringSteps:=400000)⟩

set_option maxHeartbeats 1000000 in
private theorem high_conjugate (rs : r+s=1) (cy : 1+r*s=0)
    (ha : OddQ x y a) (he : OddQ x y e) (ne : a ≠ e)
    (lx : x=s*t+r*t^2) (ly : y=r*t+s*t^2)
    (ht : t^6+t^3+1=0) : a^64=e ∧ a ≠ r := by
  have na : a^64 ≠ a := by
    clear he ne
    unfold OddQ at ha
    subst x y
    grind (ringSteps:=400000)
  let f := iterateFrobenius k 2 6
  have fr : f r=r := by change r^64=r; grind
  have fs : f s=s := by change s^64=s; grind
  have ft : f t=t := by change t^64=t; grind
  have fx : f x=x := by rw [lx,map_add,map_mul,map_mul,map_pow,fs,fr,ft]
  have fy : f y=y := by rw [ly,map_add,map_mul,map_mul,map_pow,fs,fr,ft]
  have h : OddQ x y (f a) := by
    unfold OddQ at *
    simpa only [map_pow,map_mul,map_add,map_one,fx,fy] using congrArg f ha
  refine ⟨(ha.two_roots he h ne).resolve_left na,?_⟩
  intro eq
  rw [eq] at na
  exact na fr

theorem HighData.dichotomy (d : HighData x y l m a e r s i j h)
    (ii : i=0 ∨ i=1) (jj : j=0 ∨ j=1) (hh : h=0 ∨ h=1)
    {α β : k} {b n : ℕ}
    (ax : α^b=a) (by' : β^b=1+a) (rx : α^n=r) (sy : β^n=s)
    (nw : H x ≠ 0) :
    i=j ∧ h=1 ∧ a^64=e ∧ e^64=a ∧ a ≠ r ∧ e ≠ r := by
  obtain ⟨t,lx,ly,hx,_,v⟩ := d.theta
  have wn : t+t^4 ≠ 0 := by intro eq; rw [eq,mul_zero] at hx; exact nw hx
  have tn : t ≠ 0 := by intro eq; apply wn; rw [eq]; simp
  have z : 1+(i^2+j^2)*(t^3)^2*(1+t^3)+h^2*(1+t^3)^3=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 tn) wn)
    linear_combination v
  have p : (i ≠ j ∧ h=0 ∧ t^9+t^6+1=0) ∨ (i=j ∧ h=1 ∧ t^6+t^3+1=0) := by
    clear * - z ii jj hh wn tn
    rcases ii with rfl|rfl <;> rcases jj with rfl|rfl <;> rcases hh with rfl|rfl <;> grind
  rcases p with ⟨_,_,ht⟩|⟨ij,he,ht⟩
  · obtain ⟨u,w,ne⟩ := incompatible d.rs d.cy d.ha lx ly ht
    have rs := d.rs
    have cy := d.cy
    have o := smaller_order (α:=α) (β:=β) (n:=n) (j:=b*21)
      (by rw [rx]; grind) (by rw [rx]; grind) (by rw [rx,sy]; grind)
      (by rw [show 3*(b*21)=b*63 by ring,pow_mul,ax,u])
      (by rw [show 3*(b*21)=b*63 by ring,pow_mul,by',w])
    rw [pow_mul,mul_pow,ax,by'] at o
    exact (ne o).elim
  obtain ⟨ae,ar⟩ := high_conjugate d.rs d.cy d.ha d.he d.ne lx ly ht
  obtain ⟨ea,er⟩ := high_conjugate d.rs d.cy d.he d.ha d.ne.symm lx ly ht
  exact ⟨ij,he,ae,ea,ar,er⟩

end MSW.Place
