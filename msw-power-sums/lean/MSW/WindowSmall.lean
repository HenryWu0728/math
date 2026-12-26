module

public import MSW.OddDigitSlope

@[expose] public section
noncomputable section
namespace MSW.Place.Window
variable {k : Type*} [Field k] [CharP k 2]
variable {A B R S L M z w l m : k}

theorem small0 (ab : A+B=1) (a : A≠0) (b : B≠0)
    (lx : L*A^2=z) (ly : M*B^2=z)
    (h : z*((A^2)^2+A)=(A*B)^2*(A^2+A)) :
    L*(1+A*B)=B^2 ∧ M*(1+A*B)=A^2 := by
  have f : (A^2)^2+A=A*B*(1+A*B) := by clear * - ab; grind
  have g : A^2+A=A*B := by clear * - ab; grind
  rw [f,g] at h
  have z0 : z*(1+A*B)=(A*B)^2 :=
    mul_right_cancel₀ (mul_ne_zero a b) (by linear_combination h)
  exact ⟨mul_right_cancel₀ (pow_ne_zero 2 a) (by linear_combination (1+A*B)*lx+z0),
    mul_right_cancel₀ (pow_ne_zero 2 b) (by linear_combination (1+A*B)*ly+z0)⟩

set_option maxHeartbeats 1600000 in
private theorem solve_small (ab : A+B=1) (a : A≠0) (b : B≠0) (c : 1+A*B≠0)
    (h : (R+A^2)^2=(1+A*B)^2*(1+R*(1+R)))
    (d : A*B*(R+A^2)=(1+A*B)^2*(R+A)) :
    R=A^4 ∧ (A*B)^2=(1+A*B)^3 := by
  have e : A*B + (1+A*B)^2 ≠ 0 := by
    intro x
    have t : A*B*(A^2+A)=0 := by grind
    have k : A^2+A=A*B := by grind
    rw [k] at t
    exact mul_ne_zero (mul_ne_zero a b) (mul_ne_zero a b) t
  have p : (A*B)^2=(1+A*B)^3 := by grind (ringSteps := 500000)
  refine ⟨mul_left_cancel₀ e ?_,p⟩
  clear * - ab d p
  grind

theorem small1 (ab : A+B=1) (a : A≠0) (b : B≠0) (c : 1+A*B≠0) (rs : R+S=1)
    (lx : L*A^2=z) (ly : M*B^2=z)
    (h : z*((A^2)^2+A)=(A*B)^2*(A^2+A))
    (d : w*((A^2)^2+A)+z=(A*B)^2)
    (l1 : l*A^2=w+A) (m1 : m*B^2=w+B)
    (line : (R*L+S*M)^2=1+R*S) (slope : R*l+S*m=0) :
    R=A^4 ∧ (A*B)^2=(1+A*B)^3 := by
  obtain ⟨l0,m0⟩ := small0 ab a b lx ly h
  have rs' : S=1+R := by grind
  have x : (R*L+S*M)*(1+A*B)=R+A^2 := by
    rw [add_mul,mul_assoc,mul_assoc S,l0,m0]
    clear * - ab rs
    grind
  have e : (R+A^2)^2=(1+A*B)^2*(1+R*(1+R)) := by
    rw [← x,mul_pow,line,rs',mul_comm]
  have y : w*(R+A^2)=A*B*(R+A) := by
    have eq : R*(w+A)*B^2+S*(w+B)*A^2=0 := by
      linear_combination A^2*B^2*slope - R*B^2*l1 - S*A^2*m1
    clear * - eq ab rs
    grind
  have w0 : w*(1+A*B)^2=(A*B)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero a b)
    clear * - ab d h a b
    grind
  apply solve_small ab a b c e
  apply mul_left_cancel₀ (mul_ne_zero a b)
  linear_combination (1+A*B)^2*y - (R+A^2)*w0

theorem high_small (ab : A+B=1) (a : A≠0) (b : B≠0) (c : 1+A*B≠0) (rs : R+S=1)
    (cy : 1+R*S=0) (lx : L*A^2=z) (ly : M*B^2=z)
    (h : z*((A^2)^2+A)=(A*B)^2*(A^2+A))
    (g : R*(L+w*L^2)+S*(M+w*M^2)=0) (hw : w=0 ∨ w=1) : False := by
  obtain ⟨l0,m0⟩ := small0 ab a b lx ly h
  have e := congrArg (fun x ↦ x*(1+A*B)^2) g
  rw [show (R*(L+w*L^2)+S*(M+w*M^2))*(1+A*B)^2=
    R*(L*(1+A*B)*(1+A*B)+w*(L*(1+A*B))^2)+S*(M*(1+A*B)*(1+A*B)+w*(M*(1+A*B))^2)
    by ring,l0,m0,zero_mul] at e
  clear * - a b c ab rs cy e hw
  rcases hw with rfl|rfl <;> grind

end MSW.Place.Window
