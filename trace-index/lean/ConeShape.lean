import FiberShift
namespace TraceIndex
namespace Cone
variable {S : Semigroup} {q a b d n p g h e t i j k x y z w r c : Nat}

inductive Kind where
  | binary | fixed | moving

/-- Bounds for the pure line and for the possible third generator.
For a fixed third generator, t=0 means that there is no upper bound. -/
structure Shape where
  d : Nat
  c : Nat
  r : Nat
  t : Nat
  kind : Kind
  tie : Prop

def Normal (s : Shape) (x y z : Nat) :=
  (z=0 ∧ y≤s.r) ∨
  (z=1 ∧ s.kind=Kind.fixed ∧ y=0 ∧ (s.t=0 ∨ x<s.t)) ∨
  (z=1 ∧ s.kind=Kind.moving ∧ x=0 ∧ y<s.t)

def Live (s : Shape) (x y z : Nat) := Normal s x y z ∨ (s.tie ∧ z=0 ∧ y=s.r+1)

/-- The auxiliary Z is set to zero in the two-variable case. -/
def Survives (S : Semigroup) (s : Shape) (x y z : Nat) :=
  (s.kind=Kind.binary → z=0) ∧ Minimal S (x+y+z) (y*s.d+z*s.c)

structure Model (S : Semigroup) (s : Shape) : Prop where
  dp : 0<s.d
  collision : s.tie → s.kind=Kind.fixed ∧ s.t=0 ∧ s.c=(s.r+1)*s.d
  separate : s.kind=Kind.fixed → ∀ i, i≤s.r → i*s.d ≠ s.c
  move : s.kind=Kind.moving → s.d<s.c
  criterion : ∀ x y z, Survives S s x y z ↔ Live s x y z
  spans : ∀ i v, Minimal S i v → ∃ x y z, Normal s x y z ∧ i=x+y+z ∧ v=y*s.d+z*s.c

def binary (d r : Nat) : Shape := ⟨d,0,r,0,.binary,False⟩
def fixed (q a d n c : Nat) : Shape :=
  ⟨d,c,fixedRho a n d,if n≤d+1 then 0 else (n-1)*q+2,.fixed,n=d+1⟩
def moving (a d c t : Nat) : Shape := ⟨d,c,a-1,t,.moving,False⟩

theorem binary_model (dp : 0<d) (all : ∀ j x, Minimal S j x ↔ Line d (min j r) x) :
    Model S (binary d r) := by
  refine ⟨dp,by simp [binary],by simp [binary],by simp [binary],?_,?_⟩
  · intro x y z
    simp [Survives,Live,Normal,binary,all,Line]
    intro hz
    constructor
    · rintro ⟨k,hk,he⟩
      have := Nat.eq_of_mul_eq_mul_right dp he
      omega
    intro hy
    exact ⟨y,by omega,rfl⟩
  intro i v hm
  obtain ⟨k,hk,rfl⟩ := (all _ _).mp hm
  exact ⟨i-k,k,0,.inl ⟨rfl,by change k≤r; omega⟩,by omega,by simp [binary]⟩

theorem fixed_model (F : Fixed S q a d b n h c) :
    Model S (fixed q a d n c) := by
  have m := F.minus
  have dp := m.dPos
  have pa := m.aPos
  have ha := m.aMem
  have last := ((m.layout (a+q*d)).mpr (.inl ⟨q,by omega,rfl⟩)).1
  have hn := F.hn
  have hh := F.hh
  have eb := m.eq
  have ez := F.ez
  have he := F.he
  have ea := F.ea
  have bal := F.balance
  have mix : M S (c+d) := by
    have en : (n-1)*a+a=n*a := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
    rw [show c+d=(n-1)*a by omega]
    exact ⟨multiples ha.1 _,Nat.mul_pos (by omega) pa⟩
  have pair : ∃ u, M S u ∧ c+c=2*d+u := by
    refine ⟨_,⟨multiples last.1 (h-1),Nat.mul_pos (by omega) last.2⟩,?_⟩
    have eq := congrArg (fun x : Nat => x*a) he
    change (h+d+1)*a=2*n*a at eq
    have e2 : d*a=(h-1)*(q*d)+4*d := by
      rw [Nat.mul_comm d a,ea,Nat.add_mul,Nat.mul_assoc]
    rw [Nat.succ_mul,Nat.add_mul h,Nat.mul_assoc 2,Nat.two_mul] at eq
    have e3 : (h-1)*a+a=h*a := by rw [← Nat.succ_mul,show (h-1).succ=h by omega]
    rw [Nat.mul_add]; omega
  refine ⟨dp,?_,?_,by simp [fixed],?_,?_⟩
  · change n=d+1 → _
    intro tie
    rw [show n-1=d by omega] at bal
    refine ⟨rfl,by simp [fixed,tie],?_⟩
    change c=(fixedRho a n d + 1)*d
    rw [fixedRho,if_pos (by omega : n≤d+1),show a-2+1=a-1 by omega]
    omega
  · intro _ i hi eq
    change i≤fixedRho a n d at hi
    change i*d=c at eq
    by_cases l : i≤a-2
    · exact F.no_lower l S.zero eq
    unfold fixedRho at hi
    split at hi
    · omega
    have := Nat.mul_lt_mul_of_pos_right (show d<n-1 by omega) pa
    rw [show i=a-1 by omega] at eq
    omega
  · intro x y z
    by_cases pos : 1≤x+y+z
    · simp only [Survives,fixed,Live,Normal,fixed_normal F mix pair pos (by omega : y+z≤x+y+z)]
      simp only [fixedRho]
      split <;> simp <;> omega
    rw [show x=0 by omega,show y=0 by omega,show z=0 by omega]
    simp [Survives,Live,Normal,fixed,zero_class]
  intro i v hm
  obtain ⟨u,hu,eu⟩ := pair
  by_cases pos : 1≤i
  · rcases ((fixed_all F mix.1 ⟨u,hu.1,eu⟩).2 i v pos).mp hm with ⟨k,hk,rfl⟩|⟨le,rfl⟩
    · exact ⟨i-k,k,0,.inl ⟨rfl,by change k≤fixedRho a n d; omega⟩,by omega,by simp [fixed]⟩
    exact ⟨i-1,0,1,.inr (.inl ⟨rfl,rfl,rfl,by simp only [fixed]; split <;> omega⟩),
      by omega,by simp [fixed]⟩
  rw [show i=0 by omega] at hm
  obtain ⟨⟨_,k,ht,hk,eq⟩,hn'⟩ := hm
  cases ht
  have vz : v=0 := by
    by_cases hp : 0<k
    · exact False.elim (hn' ⟨0,k,power_zero _ _,⟨hk,hp⟩,eq⟩)
    omega
  exact ⟨0,0,0,.inl ⟨rfl,Nat.zero_le _⟩,by omega,by simp [vz]⟩

theorem moving_model (m : Plus S q a d b p) (hq : 2≤q)
    (et : t=(p-1)*q+2) (ea : a=2*t) (ec : c=(p-1)*a+t*d)
    (ht : Three S d c) : Model S (moving a d c t) := by
  have dp := m.dPos
  have pa := m.aPos
  have hp := m.pos
  have ma := ((m.layout a).mpr (.inl ⟨0,by omega,by simp⟩)).1
  have last := ((m.layout (a+q*d)).mpr (.inl ⟨q,by omega,rfl⟩)).1
  have mix : M S (c+c) := by
    have hd : d*a=2*(t*d) := by rw [Nat.mul_comm d a,ea,Nat.mul_assoc]
    have he : c+c=(2*(p-1)+d)*a := by rw [Nat.add_mul,Nat.mul_assoc]; omega
    rw [he]; exact ⟨multiples ma.1 _,Nat.mul_pos (by omega) pa⟩
  have ez : c=2*d+(p-1)*(a+q*d) := by
    rw [ec,et,Nat.add_mul,Nat.mul_add (p-1),Nat.mul_assoc]
    omega
  have hu : M S ((p-1)*(a+q*d)) :=
    ⟨multiples last.1 _,Nat.mul_pos (by omega) last.2⟩
  have dz : d<c := by omega
  refine ⟨dp,by simp [moving],by simp [moving],fun _ => dz,?_,?_⟩
  · intro x y z
    by_cases pos : 1≤x+y+z
    · simp only [Survives,moving,Live,Normal,
        moving_normal m hq et ea ec ht mix ⟨_,hu,ez⟩ pos (by omega : y+z≤x+y+z)]
      simp; omega
    rw [show x=0 by omega,show y=0 by omega,show z=0 by omega]
    simp [Survives,Live,Normal,moving,zero_class]
  intro i v hm
  by_cases pos : 1≤i
  · have pow := moving_all m hq et ea ec ht dz mix.1 ⟨_,hu.1,ez⟩
    rcases (pow.2 _ _ pos).mp hm with ⟨k,hk,rfl⟩ | ⟨le,rfl⟩
    · exact ⟨i-k,k,0,.inl ⟨rfl,by change k≤a-1; omega⟩,by omega,by simp [moving]⟩
    exact ⟨0,i-1,1,.inr (.inr ⟨rfl,rfl,rfl,by change i-1<t; omega⟩),
      by omega,by simp [moving,Nat.add_comm]⟩
  rw [show i=0 by omega] at hm
  obtain ⟨⟨_,k,hs,hk,eq⟩,hn⟩ := hm
  cases hs
  have vz : v=0 := by
    by_cases h : 0<k
    · exact False.elim (hn ⟨0,k,power_zero _ _,⟨hk,h⟩,eq⟩)
    omega
  exact ⟨0,0,0,.inl ⟨rfl,Nat.zero_le _⟩,by omega,by simp [vz]⟩

inductive ByRow (q a d b : Nat) : Shape → Prop where
  | A {n h s} : 2 ≤ n → 2 ≤ h → 1 ≤ s → b+d=n*a →
      h+d=n*(s+1) → a=(h-1)*q+s+3 → ByRow q a d b (binary d (a-1-d/n))
  | B {n h c} : 2 ≤ n → 2 ≤ h → b+d=n*a → h+d+1=2*n →
      a=(h-1)*q+4 → b=a+c → ByRow q a d b (fixed q a d n c)
  | C {p} : 2 ≤ p → b=p*a+(p*q+1)*d → a=2*((p-1)*q+2) →
      ByRow q a d b (moving a d (extra (p-1) q a d) ((p-1)*q+2))
  | D {p L} : 2 ≤ p → 1 ≤ L → b=p*a+(p*q+1)*d →
      a=L*(p*q+1)+(p-1)*q+3 → ByRow q a d b (binary d (a-1))

theorem models (hq : 2≤q) (f : Family S q a d b) :
    ∃ s, ByRow q a d b s ∧ Model S s ∧ TorsionLaw S s.t := by
  have lay := (sufficiency hq f).layout
  have pa := ((lay a).mpr (.inl ⟨0,by omega,by simp⟩)).1.2
  have dp := f.positive
  cases theorem_5_1 hq f with
  | rowA hn hh hs eb he ea _ pow =>
    exact ⟨_,.A hn hh hs eb he ea,binary_model dp pow.2,torsion_two_law pow.2⟩
  | @rowB n h c hn hh eb he ea ez ht pow =>
    have F : Fixed S q a d b n h c :=
      ⟨⟨by omega,f.coprime,eb,lay,pa,dp⟩,hq,hn,hh,ea,he,ez,ht⟩
    exact ⟨_,.B hn hh eb he ea ez,fixed_model F,torsion_fixed_law pa F.balance pow.2⟩
  | @rowC p hp eb ea ht pow =>
    have dz : 2*d<extra (p-1) q a d := by
      unfold extra
      have := Nat.mul_pos (show 0<p-1 by omega) pa
      have := Nat.mul_le_mul_right d (show 2≤(p-1)*q+2 by omega)
      omega
    exact ⟨_,.C hp eb ea,moving_model ⟨hp,f.coprime,eb,lay,pa,dp⟩ hq rfl ea rfl ht,
      torsion_moving_law dp dz pow.2⟩
  | rowD hp hl eb ea _ pow =>
    exact ⟨_,.D hp hl eb ea,binary_model dp pow.2,torsion_two_law pow.2⟩

end Cone
end TraceIndex
