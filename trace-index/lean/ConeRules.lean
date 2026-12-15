import ConeShape
namespace TraceIndex
namespace Cone
variable {S : Semigroup} {s : Shape} {x y z u v w : Nat}

abbrev Mon := Nat × Nat × Nat
abbrev Key := Nat × Nat
def plus (m n : Mon) : Mon := (m.1+n.1,m.2.1+n.2.1,m.2.2+n.2.2)
def key (s : Shape) (m : Mon) : Key :=
  (m.1+m.2.1+m.2.2,m.2.1*s.d+m.2.2*s.c)
def kept (s : Shape) (m : Mon) := Live s m.1 m.2.1 m.2.2
def normal (s : Shape) (m : Mon) := Normal s m.1 m.2.1 m.2.2
def topY (s : Shape) : Mon := (0,s.r+1,0)
def topZ (s : Shape) : Mon := (s.r,0,1)

/-- The monomial generators in Table 6.1, with an auxiliary Z=0
for the two-variable presentation. -/
inductive Ban (s : Shape) : Mon → Prop where
  | pure : ¬s.tie → Ban s (topY s)
  | binary : s.kind=Kind.binary → Ban s (0,0,1)
  | square : s.kind≠Kind.binary → Ban s (0,0,2)
  | yz : s.kind=Kind.fixed → Ban s (0,1,1)
  | xz : s.kind=Kind.moving → Ban s (1,0,1)
  | xt : s.kind=Kind.fixed → 0<s.t → Ban s (s.t,0,1)
  | yt : s.kind=Kind.moving → Ban s (0,s.t,1)

theorem distinct (M : Model S s) (h : Normal s x y z) (k : Normal s u v w)
    (eq : key s (x,y,z)=key s (u,v,w)) : (x,y,z)=(u,v,w) := by
  have dp := M.dp
  simp only [key,Prod.mk.injEq] at eq ⊢
  have a : ∀ i j, i*s.d=j*s.d → i=j := fun _ _ => Nat.eq_of_mul_eq_mul_right dp
  have b : ∀ i j, i≤j+1 → s.kind=Kind.moving → i*s.d ≠ j*s.d+s.c := by
    intro i j hij hk
    have := M.move hk
    have le := Nat.mul_le_mul_right s.d hij
    rw [Nat.succ_mul] at le
    omega
  rcases h with ⟨rfl,hy⟩|⟨rfl,hf,rfl,_⟩|⟨rfl,hm,rfl,_⟩ <;>
    rcases k with ⟨rfl,hv⟩|⟨rfl,kf,rfl,_⟩|⟨rfl,km,rfl,_⟩ <;>
    simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.zero_add] at eq
  · have := a _ _ eq.2; omega
  · exact False.elim (M.separate kf _ hy eq.2)
  · exact False.elim (b _ _ (by omega) km eq.2)
  · exact False.elim (M.separate hf _ hv eq.2.symm)
  · omega
  · rw [hf] at km; contradiction
  · exact False.elim (b _ _ (by omega) hm eq.2.symm)
  · rw [hm] at kf; contradiction
  · omega

theorem banned (bound : s.kind=Kind.moving → s.t≤s.r+1) {m : Mon} (h : Ban s m) (k : Mon) : ¬ kept s (plus k m) := by
  obtain ⟨x,y,z⟩ := k
  cases ht : s.kind <;> cases h <;> simp_all [kept,Live,Normal,topY,plus] <;> omega

theorem dead (x y z : Nat) (h : ¬ kept s (x,y,z)) :
    (∃ k m, Ban s m ∧ (x,y,z)=plus k m) ∨
    (s.tie ∧ z=0 ∧ s.r+1<y) := by
  change ¬Live s x y z at h
  by_cases hz : z=0
  · have gt : s.r<y := Nat.lt_of_not_ge (fun le => h (.inl (.inl ⟨hz,le⟩)))
    by_cases tie : s.tie
    · have ne : y≠s.r+1 := fun eq => h (.inr ⟨tie,hz,eq⟩)
      exact .inr ⟨tie,hz,by omega⟩
    exact .inl ⟨(x,y-(s.r+1),0),_,.pure tie,by simp [topY,plus]; omega⟩
  left
  by_cases bin : s.kind=Kind.binary
  · exact ⟨(x,y,z-1),_,.binary bin,by simp [plus]; omega⟩
  by_cases sq : 2≤z
  · exact ⟨(x,y,z-2),_,.square bin,by simp [plus]; omega⟩
  have z1 : z=1 := by omega
  cases hk : s.kind with
  | binary => exact False.elim (bin hk)
  | fixed =>
    by_cases hy : y=0
    · have ng : ¬(s.t=0 ∨ x<s.t) := fun l => h (.inl (.inr (.inl ⟨z1,hk,hy,l⟩)))
      exact ⟨(x-s.t,0,0),_,.xt hk (by omega),by simp [plus]; omega⟩
    exact ⟨(x,y-1,0),_,.yz hk,by simp [plus]; omega⟩
  | moving =>
    by_cases hx : x=0
    · have ng : ¬y<s.t := fun l => h (.inl (.inr (.inr ⟨z1,hk,hx,l⟩)))
      exact ⟨(0,y-s.t,0),_,.yt hk,by simp [plus]; omega⟩
    exact ⟨(x-1,y,0),_,.xz hk,by simp [plus]; omega⟩


theorem moving_bound (h : ByRow q a d b s) (hm : s.kind=Kind.moving) : s.t≤s.r+1 := by
  cases h <;> simp [moving,binary,fixed] at hm ⊢
  omega

theorem tie_keys (M : Model S s) (ht : s.tie) (k : Mon) :
    key s (plus k (topY s))=key s (plus k (topZ s)) := by
  obtain ⟨_,_,ec⟩ := M.collision ht
  rw [Nat.succ_mul] at ec
  obtain ⟨x,y,z⟩ := k
  simp only [key,plus,topY,topZ,Prod.mk.injEq,Nat.add_zero,Nat.add_mul,Nat.one_mul]
  omega

theorem tie_live (M : Model S s) (ht : s.tie) (k : Mon) :
    kept s (plus k (topY s)) ↔ kept s (plus k (topZ s)) := by
  have eq := tie_keys M ht k
  obtain ⟨hf,_,_⟩ := M.collision ht
  obtain ⟨x,y,z⟩ := k
  simp only [key,plus,topY,topZ,Prod.mk.injEq] at eq
  simp only [kept,plus,topY,topZ,← M.criterion,Survives,hf,eq.1,eq.2]
  simp

theorem normalize_one (M : Model S s) {m : Mon} (live : kept s m) :
    ∃ n, normal s n ∧ key s m=key s n ∧
      (m=n ∨ (s.tie ∧ ∃ k, m=plus k (topY s) ∧ n=plus k (topZ s))) := by
  obtain ⟨x,y,z⟩ := m
  rcases live with h|⟨ht,hz,hy⟩
  · exact ⟨_,h,rfl,.inl rfl⟩
  have h1 : (x,y,z)=plus (x,0,0) (topY s) := by simp [plus,topY]; exact ⟨hy,hz⟩
  have H := M.collision ht
  refine ⟨plus (x,0,0) (topZ s),?_,by rw [h1,tie_keys M ht],.inr ⟨ht,_,h1,rfl⟩⟩
  exact .inr (.inl ⟨rfl,H.1,rfl,.inl H.2.1⟩)

theorem normal_unique (M : Model S s) {m n : Mon} (h : normal s m) (k : normal s n)
    (eq : key s m=key s n) : m=n := distinct M h k eq

end Cone
end TraceIndex
