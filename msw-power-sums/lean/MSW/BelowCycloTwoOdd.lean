module

public import MSW.BelowCycloMismatch

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k}
variable {x y : R} {j t m d i h n r l N : ℕ}
variable {b : Base D x y m} {w : Window b}

/-- The Newton edge determines the first nonzero coefficient up to a cube root. -/
structure Aligned (D : Place R k) (x y : R) (m n t l : ℕ) : Prop where
  shape : Shape D x y m n t
  edge : 3*t=l*D.e
  lead : D.Lo ((x^m-D.lf (D.rd x^m))^3-2^l) (3*t+1)

theorem Base.et' (b : Base D x y m) : x^m-D.lf (D.rd x^m) = b.T := by
  rw [map_pow D.lf,b.a,b.tx];ring

theorem gap_arith (ip : 0 < i) (jp : 0 < j)
    (e : (2^i+1=2*2^j-1 ∨ 2^i+1=2*2^j+1) ∨
        (2*2^i-1=2*2^j-1 ∨ 2*2^i-1=2*2^j+1)) :
    i=j ∨ i=j+1 := by
  have hi := Below.succPow ip
  have hj := Below.succPow jp
  have pi : 2 ∣ 2^i := dvd_pow_self 2 ip.ne'
  have pj : 2 ∣ 2^j := dvd_pow_self 2 jp.ne'
  have h₁ : 2^j ≤ 2^i := by omega
  have h₂ : 2^i ≤ 2^(j+1) := by rw [pow_succ];omega
  have a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₁
  have c := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂
  omega

theorem Second.low (s : Second w n) (od : Odd d) (pj : 0 < j)
    (le : b.t*2^j ≤ D.e)
    (pair : Pair D (D.lf (D.rd x)^d) (D.lf (D.rd y)^d))
    (z : 1+x^(2^j*d)+y^(2^j*d)=0) [CharP k 2] :
    w.i=1 ∧ Odd s.r := by
  obtain ⟨a,oa,ea⟩ := s.depth_odd
  obtain ⟨ex,ey,l,h,lp,oh,g,e⟩ := b.low od pj le pair z
  have j1 : j=1 := by
    by_contra hj
    have dv : 2 ∣ 2^(j-1) := dvd_pow_self 2 (by omega)
    have d' : 2 ∣ a := by
      rcases e with ⟨_,ee⟩|⟨_,ee⟩ <;>
        rw [ea,mul_assoc] at ee <;>
        rw [Nat.eq_of_mul_eq_mul_left b.tp ee] <;>
        exact dvd_mul_of_dvd_left dv _
    rw [Nat.odd_iff] at oa
    omega
  subst j
  simp only [Nat.sub_self,pow_zero,mul_one,pow_one] at e z
  have da : a=w.d/b.t+1 ∨ a=2*(w.d/b.t)-1 := by
    have ee : w.d/b.t=2^w.i := by rw [←w.hd,Nat.mul_div_cancel_left _ b.tp]
    rw [ee]
    rcases s.slopes with ⟨se,_⟩|⟨se,_⟩
    · left;apply Nat.eq_of_mul_eq_mul_left b.tp
      rw [←ea,mul_add,mul_one,w.hd,se]
    · right;apply Nat.eq_of_mul_eq_mul_left b.tp
      rw [←ea,Nat.mul_sub,mul_one,mul_left_comm,w.hd];omega
  rw [←w.hd,Nat.mul_div_cancel_left _ b.tp] at da
  have dd : a=2*2^l-1 ∨ a=2*2^l+1 := by
    rcases e with ⟨_,e⟩|⟨_,e⟩
    · exact Or.inl (Nat.eq_of_mul_eq_mul_left b.tp (ea.symm.trans e))
    · exact Or.inr (Nat.eq_of_mul_eq_mul_left b.tp (ea.symm.trans e))
  rcases gap_arith s.ip lp (by omega) with il|il
  · have g' : Gap m d w.i h := by rw [il];exact g
    have o := Nat.not_even_iff_odd.mp (fun he => s.no_long oh g' ex ey z (even_iff_two_dvd.mp he))
    have e' := s.slopes.resolve_right (fun f => Nat.not_even_iff_odd.mpr o (even_iff_two_dvd.mpr f.2))
    have a' : a=2^w.i+1 := by
      apply Nat.eq_of_mul_eq_mul_left b.tp
      rw [←ea,mul_add,mul_one,w.hd,e'.1]
    rw [il] at a' ⊢
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^l ≤ 2^1 by rw [pow_one];omega)
    exact ⟨by omega,o⟩
  · have e' : D.e=w.d+b.t := by
      rcases s.slopes with ⟨ee,_⟩|⟨ee,_⟩
      · exact ee
      exfalso
      have a' : a=2*2^w.i-1 := by
        apply Nat.eq_of_mul_eq_mul_left b.tp
        rw [←ea,Nat.mul_sub,mul_one,mul_left_comm,w.hd];omega
      rw [il,pow_succ] at a'
      have := Below.succPow lp
      omega
    exact (s.no_short oh g il lp e' ex ey z).elim

theorem Second.high (s : Second w n)
    (e : D.Lo (b.T^(2^w.i)+w.s^2) D.e)
    (de : 3*w.d=2*D.e) : w.i=1 ∧ Odd s.r := by
  have tp := b.tp
  have twice := s.twice
  have odd : Odd s.r := by
    by_contra no
    have h := s.main 0 (by omega) (by omega)
    rw [add_zero,digit,ite_eq_right (mt Nat.odd_iff.mpr no),one_mul] at h
    have g := (b.et.mul w.ls).le (h.combine (e.left (1+b.T)).neg (by ring) le_rfl le_rfl)
    omega
  have he := s.slopes.resolve_right (fun e => Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr e.2))
  have ii : 2^w.i=2 := by
    apply Nat.eq_of_mul_eq_mul_left b.tp
    rw [w.hd]
    omega
  exact ⟨(Nat.pow_right_injective (by decide : 1<2)) (ii.trans (pow_one 2).symm),odd⟩

theorem Second.aligned (s : Second w n) (ii : w.i=1) (o : Odd s.r)
    (cx : D.rd x^3=1) (cy : D.rd y^3=1) (zn : S x y n=0) :
    Aligned D x y m n b.t 1 := by
  have he := (s.slopes.resolve_right
    (fun e => Nat.not_even_iff_odd.mpr o (even_iff_two_dvd.mpr e.2))).1
  have hd := w.hd
  rw [ii,pow_one] at hd
  have tt : 3*b.t=D.e := by omega
  have tp := b.tp
  have ze : S x y m=0 := by unfold S;rw [b.tx,b.ty];linear_combination b.pair.sum
  refine ⟨⟨b.om,cx,cy,ze,zn,tp,b.et.as_eq b.et'.symm,.inl ⟨tt,?_,s.r,o,?_⟩⟩,
    by omega,?_⟩
  · have e := congrArg D.rd (s.ex.trans b.a.symm)
    simpa using e
  · have g := s.nr;rw [ii] at g; exact g
  rw [b.et',pow_one]
  have e := s.main 0 (by omega) (by omega)
  have es := w.es
  rw [ii,pow_one] at e es
  rw [add_zero,digit,ite_eq_left (Nat.odd_iff.mp o),zero_mul,add_zero] at e
  have es' : D.Lo (b.T^3+2) (3*b.t+1) := by
    apply (b.et.pow 2).cancel
    exact (D.at_two.lo.mul e).combine ((D.at_two.lo.mul (b.et.lo.pow 3)).neg)
      (by linear_combination -b.T*es) (by omega) (by omega)
  have d2 := D.at_two.lo.mul D.at_two.lo
  exact (es'.combine d2.neg (c:=b.T^3-2) (j:=3*b.t+1)
    (by ring) le_rfl (by omega))

end MSW.Place.Cyclo
