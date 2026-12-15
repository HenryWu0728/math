import Reduction
import RegularX
namespace TraceIndex
namespace Cone
variable {S : TraceIndex.Semigroup} {K : Type} [Field K] {s : Shape}
  {q a d b : ℕ} {m n k : Mon}


theorem pure_nonempty (H : ByRow q a d b s) : 0<s.r := by
  cases H with
  | @A n h j hn hh _ _ he ea =>
    have lo : d/n<j+1 := (Nat.div_lt_iff_lt_mul (by omega : 0<n)).mpr
      (by rw [Nat.mul_comm]; omega)
    change 0<a-1-d/n
    omega
  | B _ _ _ _ ea _ => simp only [fixed,fixedRho]; split <;> omega
  | C _ _ ea => simp only [moving]; omega
  | D _ _ _ ea => simp only [binary]; omega

theorem flat_free (ht : s.t=0) :
    Flat s m ↔ (∃ i, i≤s.r ∧ m=(0,i,0)) ∨ (s.kind=Kind.fixed ∧ m=(0,0,1)) := by
  obtain ⟨x,y,z⟩ := m
  simp only [Flat,normal,Normal,ht]
  constructor
  · rintro ⟨rfl,⟨rfl,hy⟩|⟨rfl,h,rfl,_⟩|⟨_,_,_,h⟩⟩
    · exact .inl ⟨_,hy,rfl⟩
    · exact .inr ⟨h,rfl⟩
    omega
  rintro (⟨i,hi,h⟩|⟨hf,h⟩)
  · cases h; exact ⟨rfl,.inl ⟨rfl,hi⟩⟩
  cases h; exact ⟨rfl,.inr (.inl ⟨rfl,hf,rfl,.inl trivial⟩)⟩

def InSocle (s : Shape) (p : Poly K) :=
  varY K*p∈artin s K ∧ varZ K*p∈artin s K

theorem multiply_at (p : Poly K) (m k : Mon) :
    (term m (1:K)*p) (m+k) = p k := by
  rw [term,AddMonoidAlgebra.single_mul_apply_aux p 1 m (m+k) k
    (fun _ => add_left_cancel_iff),one_mul]

theorem socle_iff (M : Model S s) (H : ByRow q a d b s) (ht : s.t=0) (p : Poly K) :
    InSocle s p ↔ ∀ i, i<s.r → p (0,i,0)=0 := by
  have hr := pure_nonempty H
  constructor
  · intro h i hi
    have e := (artin_iff M H hr _).mp h.1 ((0,1,0)+(0,i,0)) ((flat_free ht).mpr
      (.inl ⟨1+i,by omega,rfl⟩))
    rwa [varY,multiply_at] at e
  intro hp
  constructor
  · apply (artin_iff M H hr _).mpr
    intro m hm
    rcases (flat_free ht).mp hm with ⟨i,hi,rfl⟩|⟨_,rfl⟩
    · cases i with
      | zero =>
        apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add (g:=(0,1,0))
        rintro ⟨⟨x,y,z⟩,he⟩
        have e : 0=1+y := congrArg (fun m : Mon => m.2.1) he
        omega
      | succ i =>
        rw [show ((0,i+1,0):Mon)=(0,1,0)+(0,i,0) by
          change (0,i+1,0)=(0+0,1+i,0+0); simp [Nat.add_comm],varY,multiply_at]
        exact hp _ (by omega)
    apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add (g:=(0,1,0))
    rintro ⟨⟨x,y,z⟩,he⟩
    have e : 0=1+y := congrArg (fun m : Mon => m.2.1) he
    omega
  apply (artin_iff M H hr _).mpr
  intro m hm
  rcases (flat_free ht).mp hm with ⟨i,_,rfl⟩|⟨_,rfl⟩
  · apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add (g:=(0,0,1))
    rintro ⟨⟨x,y,z⟩,he⟩
    have e : 0=1+z := congrArg (fun m : Mon => m.2.2) he
    omega
  exact (multiply_at p (0,0,1) (0,0,0)).trans (hp 0 hr)

noncomputable def socleForm (s : Shape) (c u : K) :=
  term (0,s.r,0) c + term (0,0,1) u

theorem socle_basis (M : Model S s) (H : ByRow q a d b s) (ht : s.t=0)
    (p : Poly K) (c u : K) :
    p-socleForm s c u ∈ artin s K ↔
      InSocle s p ∧ p (0,s.r,0)=c ∧ (s.kind=Kind.fixed → p (0,0,1)=u) := by
  have hr := pure_nonempty H
  rw [artin_iff M H hr,socle_iff M H ht]
  have sub : ∀ f g : Poly K, ∀ t, (f-g) t=f t-g t := fun _ _ _ => rfl
  have plus : ∀ f g : Poly K, ∀ t, (f+g) t=f t+g t := fun _ _ _ => rfl
  simp only [socleForm,term,sub,plus,sub_eq_zero,AddMonoidAlgebra.single_apply]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have := h (0,i,0) ((flat_free ht).mpr (.inl ⟨i,by omega,rfl⟩))
      simpa [show s.r≠i by omega] using this
    · simpa using h _ ((flat_free ht).mpr (.inl ⟨_,Nat.le_refl _,rfl⟩))
    intro hf
    simpa using h _ ((flat_free ht).mpr (.inr ⟨hf,rfl⟩))
  rintro ⟨hp,ec,eu⟩ m hm
  rcases (flat_free ht).mp hm with ⟨i,hi,rfl⟩|⟨hf,rfl⟩
  · by_cases eq : i=s.r
    · subst i; simp [ec]
    simp [hp i (by omega),Ne.symm eq]
  simp [eu hf]

end Cone
end TraceIndex
