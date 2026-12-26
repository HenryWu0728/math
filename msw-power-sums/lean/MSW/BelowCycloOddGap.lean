module

public import MSW.BelowCycloHigh
public import MSW.BelowCycloShape

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2] [CharZero R]
variable {x y T A B : R} {j t m d i h n : ℕ}
variable {b : Base D x y m} (w : Window b)

omit [CharP k 2] [CharZero R] in
theorem triple {a b c : R} {p q r N : ℕ}
    (ea : D.Ex a p) (eb : D.Ex b q) (ec : D.Ex c r)
    (e : D.Lo (a+b+c) N) (lt : p < N) :
    (p=q ∧ p≤r) ∨ (p=r ∧ p≤q) ∨ (q=r ∧ q≤p) := by
  rcases lt_trichotomy p q with l|l|l
  · exact Or.inr (Or.inl ⟨(ea.plus eb.lo l).tie ec e lt,l.le⟩)
  · have cr := ec.le (e.combine (ea.lo.add (eb.lo.down l.le)).neg (by ring) lt.le le_rfl)
    exact Or.inl ⟨l,cr⟩
  · have eq := eb.plus ea.lo l
    exact Or.inr (Or.inr ⟨eq.tie ec (e.as_eq (by ring)) (by omega),l.le⟩)

structure Second (n : ℕ) where
  r : ℕ
  rp : 0 < r
  nr : n=m+2^w.i*2*r
  ip : 0 < w.i
  ra : b.B^(2^w.i)=b.A
  rb : b.A^(2^w.i)=b.B
  ex : D.lf (D.rd x)^n=b.A
  ey : D.lf (D.rd y)^n=b.B
  main : ∀ h : ℕ, 2*h≤w.d → h≤2*w.d-D.e →
    D.Lo ((1+b.T)*(b.T^(2^w.i)+digit R r*w.s^2)+b.T*w.s) (D.e+h)

theorem second [PerfectRing k 2] (on' : Odd n) (mn : m<n)
    (pq : Pair D (D.lf (D.rd x)^n) (D.lf (D.rd y)^n)) (z : 1+x^n+y^n=0) :
    Nonempty (Second w n) := by
  obtain ⟨ex,ey⟩ := b.pair_odd on' pq z
  obtain ⟨i,h,ip,oh,g⟩ := gap b.om on' mn.ne
  have gn : n=m+2^i*h := g.resolve_right (by omega)
  have gt := w.gap_high on' ip oh gn pq z
  obtain ⟨r,gr⟩ := (pow_dvd_pow (2:ℕ) (show w.i+1 ≤ i by omega)).trans (dvd_mul_right (2^i) h)
  rw [pow_succ] at gr
  rw [gr] at gn
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at gn;omega)
  have ze : 1+(b.A+b.T)*b.u^(2^w.i*2*r)+(b.B-b.T)*b.v^(2^w.i*2*r)=0 := by
    have xx : x^n = b.A*b.u^n := by conv => lhs;rw [b.ex,mul_pow,ex]
    have yy : y^n = b.B*b.v^n := by conv => lhs;rw [b.ey,mul_pow,ey]
    rw [xx,yy,gn,pow_add,pow_add,b.xu,b.yv] at z
    linear_combination z + b.T*(b.v^(2^w.i*2*r)-b.u^(2^w.i*2*r))*b.pair.prod
  have rt := b.et.lo.red b.tp
  obtain ⟨a,c,_⟩ := w.high (h:=0) (by omega) (by omega) b.pair rt rp ze
  have ii : 0 < w.i := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,pow_zero,pow_one] at a
    exact b.pair.sep (congrArg D.rd a)
  exact ⟨⟨r,rp,gn,ii,a.symm,c.symm,ex,ey,fun h hh fh =>
    (w.high hh fh b.pair rt rp ze).2.2⟩⟩

variable {w}

omit [CharP k 2] [CharZero R] in
theorem Second.twice (s : Second w n) : 2*b.t ≤ w.d := by
  rw [←w.hd,mul_comm 2]
  exact Nat.mul_le_mul_left _ (Below.succPow s.ip)

omit [CharP k 2] [CharZero R] in
theorem Second.slopes (s : Second w n) :
    (D.e=w.d+b.t ∧ (Odd s.r ∨ 4*b.t ≤ w.d)) ∨
    (D.e+b.t=2*w.d ∧ 2 ∣ s.r) := by
  have e := s.main 0 (by omega) (by omega)
  rw [add_zero] at e
  have de := w.de
  have ed := w.ed
  have tp := b.tp
  have twice := s.twice
  have un : D.rd (1+b.T) ≠ 0 := by simp [b.et.lo.red tp]
  unfold digit at e
  split at e
  · rename_i odd
    rw [zero_mul,add_zero] at e
    have he := (w.tq.scale un).tie (b.et.mul w.ls) e de
    exact Or.inl ⟨by omega, Or.inl (Nat.odd_iff.mpr odd)⟩
  · rename_i even
    rw [one_mul,mul_add] at e
    have he := triple (w.tq.scale un) ((w.ls.pow 2).scale un) (b.et.mul w.ls) e de
    have r : 2 ∣ s.r := by omega
    rcases he with he|he|he
    · exact Or.inr ⟨by omega,r⟩
    · by_cases ii : w.i=1
      · have hd := w.hd
        rw [ii,pow_one] at hd
        exact Or.inr ⟨by omega,r⟩
      have hi := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤w.i by have := s.ip;omega)
      have ht : 4*b.t ≤ w.d := by
        rw [←w.hd,mul_comm 4]
        exact Nat.mul_le_mul_left _ hi
      exact Or.inl ⟨by omega,Or.inr ht⟩
    · exact Or.inr ⟨by omega,r⟩

omit [CharP k 2] [CharZero R] in
theorem Second.depth_odd (s : Second w n) : ∃ a : ℕ, Odd a ∧ D.e=b.t*a := by
  have hi := even_iff_two_dvd.mpr (dvd_pow_self 2 s.ip.ne')
  rw [Nat.even_iff] at hi
  rcases s.slopes with ⟨e,_⟩|⟨e,_⟩
  · exact ⟨2^w.i+1,Nat.odd_iff.mpr (by omega),by rw [e,←w.hd,mul_add,mul_one]⟩
  · exact ⟨2*2^w.i-1,Nat.odd_iff.mpr (by have := Below.succPow s.ip;omega),
      by rw [Nat.mul_sub,mul_one,mul_left_comm,w.hd];omega⟩

end MSW.Place.Cyclo
