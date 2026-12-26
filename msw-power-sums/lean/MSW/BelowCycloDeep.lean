module

public import MSW.BelowCycloWindow

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x y T A B P Q u v : R} {j t m d i h n : ℕ}

theorem unequal (ab : Pair D A B) (pq : Pair D P Q)
    {C F G H : R} (c : D.rd C=0) (f : D.rd F=0) (g : D.rd G=1) (h : D.rd H=1)
    (e : A*(u+u^2*C)+B*(v+v^2*F)=0)
    (e' : P*(u+u^2*G)+Q*(v+v^2*H)=0) : u=0 := by
  have un : IsUnit (B*(1+v*F)) := (D.un _).mp (by simp [f,ab.nb])
  obtain ⟨l,rfl⟩ : u ∣ v := by
    apply un.dvd_mul_left.mp
    exact ⟨-(A*(1+u*C)),by linear_combination e⟩
  by_contra nz
  have r : A*(1+u*C)+B*l*(1+u*l*F)=0 := by
    apply mul_left_cancel₀ nz
    linear_combination e
  have r' := congrArg D.rd r
  simp [c,f] at r'
  have a := congrArg D.rd ab.sq
  have b := congrArg D.rd ab.sq'
  have p := congrArg D.rd ab.prod
  rw [map_pow] at a b
  rw [map_mul,map_one] at p
  have l' : D.rd l=D.rd B := by
    apply mul_left_cancel₀ ab.nb
    rw [←sq,b]
    exact (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact r')).trans (CharTwo.neg_eq _)
  have nA : D.rd A ≠ 1 := by
    intro he
    apply ab.sep
    rw [←a,he,one_pow]
  rcases ab.compare pq with ⟨pa,qb⟩|⟨pa,qb⟩
  · rw [pa,qb] at e'
    have s : A*(G-C)+B*l^2*(H-F)=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 nz)
      linear_combination e'-e
    have t := congrArg D.rd s
    simp [c,f,g,h,l',b,mul_comm (D.rd B),p] at t
    exact nA ((eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _))
  · rw [pa,qb] at e'
    have s : B+A*l + u*(B*G+A*l^2*H)=0 := by
      apply mul_left_cancel₀ nz
      linear_combination e'
    have t := congrArg D.rd s
    simp [g,h,l',b,p,←sq,a,CharTwo.add_self_eq_zero] at t
    have hB : D.rd B=1 := (eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _)
    exact nA (by rw [←b,hB,one_pow])

variable [CharZero R]

theorem raw (ab : Pair D A B) (np : 0<n)
    (e : 1+A*(1+2*u)^n+B*(1+2*v)^n=0) :
    ∃ C F : R, D.rd C=D.rd (digit R n) ∧ D.rd F=D.rd (digit R n) ∧
      A*(u+u^2*C)+B*(v+v^2*F)=0 := by
  obtain ⟨r,er⟩ := normalize D u n
  obtain ⟨s,es⟩ := normalize D v n
  obtain ⟨a,ea⟩ := digit_mod n r
  obtain ⟨b,eb⟩ := digit_mod n s
  rw [er,es,ea,eb] at e
  refine ⟨digit R n+2*a,digit R n+2*b,by simp [map_ofNat,CharTwo.two_eq_zero],
    by simp [map_ofNat,CharTwo.two_eq_zero],?_⟩
  apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne (Nat.cast_ne_zero (R:=R).mpr np.ne'))
  linear_combination e-ab.sum

theorem Base.lowest (b : Base D x y m) (np : 0<n) (en : 2 ∣ n)
    (pair : Pair D (D.lf (D.rd x)^n) (D.lf (D.rd y)^n)) (z : 1+x^n+y^n=0) :
    b.t < D.e := by
  by_contra! le
  have r : D.Lo (b.u^m-1) D.e :=
    ((b.et.lo.left b.B).down le).as_eq (by rw [b.xu];ring)
  have s : D.Lo (b.v^m-1) D.e :=
    ((b.et.lo.left (-b.A)).down le).as_eq (by rw [b.yv];ring)
  obtain ⟨U,eU⟩ := D.at_two.dvd (pow_close D b.ru b.om r).1
  obtain ⟨V,eV⟩ := D.at_two.dvd (pow_close D b.rv b.om s).1
  have u : b.u=1+2*U := by linear_combination eU
  have v : b.v=1+2*V := by linear_combination eV
  have zm : 1+b.A*(1+2*U)^m+b.B*(1+2*V)^m=0 := by
    rw [←u,←v,b.xu,b.yv]
    linear_combination b.pair.sum
  have om := Nat.odd_iff.mp b.om
  obtain ⟨C,F,c,f,e⟩ := raw b.pair (by omega : 0<m) zm
  have zn : 1+D.lf (D.rd x)^n*(1+2*U)^n+D.lf (D.rd y)^n*(1+2*V)^n=0 := by
    rw [←u,←v,←mul_pow,←mul_pow,←b.ex,←b.ey]
    exact z
  obtain ⟨G,H,g,h,e'⟩ := raw pair np zn
  simp [digit,om] at c f
  simp [digit,show n%2≠1 by omega] at g h
  have uz := unequal b.pair pair c f g h e e'
  have eq := b.xu
  rw [u,uz,mul_zero,add_zero,one_pow] at eq
  exact mul_ne_zero ((D.un _).mp b.pair.nb).ne_zero b.et.ne (by linear_combination -eq)

theorem double_high (ab : Pair D A B) (ru : D.rd u=0) (rv : D.rd v=0)
    (mp : 0<m) (mn : m<n)
    (e : 1+A*(1+2*u)^m+B*(1+2*v)^m=0)
    (e' : 1+A*(1+2*u)^n+B*(1+2*v)^n=0) :
    ∃ j : ℕ, 0<j ∧ (1+2*u)^j=1 ∧ (1+2*v)^j=1 := by
  have gp := Nat.gcd_pos_of_pos_left n mp
  let g := m.gcd n
  obtain ⟨h,eh⟩ := Nat.gcd_dvd_left m n
  obtain ⟨i,ei⟩ := Nat.gcd_dvd_right m n
  have hp : 0 < h := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at eh;omega)
  have hi : h < i := lt_of_mul_lt_mul_left (by unfold g;omega : g*h < g*i) (Nat.zero_le _)
  have ho : Odd h ∨ Odd i := by
    by_contra! neg
    have dg : g*2 ∣ g := Nat.dvd_gcd
      (by rw [eh];exact mul_dvd_mul_left _ (even_iff_two_dvd.mp neg.1))
      (by rw [ei];exact mul_dvd_mul_left _ (even_iff_two_dvd.mp neg.2))
    have := Nat.le_of_dvd gp dg
    unfold g at *
    omega
  obtain ⟨r,er⟩ := mulPowErr u g
  obtain ⟨s,es⟩ := mulPowErr v g
  rw [eh,pow_mul,pow_mul,er,es, mul_assoc 2 u,mul_assoc 2 v] at e
  rw [ei,pow_mul,pow_mul,er,es, mul_assoc 2 u,mul_assoc 2 v] at e'
  obtain ⟨a,b⟩ := Below.curvature D (by simp [ru]) (by simp [rv]) ab.na ab.nb ab.sum hp hi ho e e'
  rw [mul_assoc,a,mul_zero,add_zero] at er
  rw [mul_assoc,b,mul_zero,add_zero] at es
  exact ⟨g,gp,er,es⟩

end MSW.Place.Cyclo
