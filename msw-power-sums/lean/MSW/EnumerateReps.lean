module

public import MSW.RecoveryPoints

@[expose] public section
noncomputable section
namespace MSW.Recovery.Reps

variable {a b c : ℕ} {A B C ω : ℂ}

/-- A representative before imposing the hyperplane equation. -/
structure Row where
  x : ℂ
  y : ℂ
  z : ℂ
  t : ℂ

def row (ω : ℂ) (i : Idx a b c A B C) : Row :=
  match i with
  | .inl r => ⟨r.val.1,r.val.2.1,r.val.2.2,1⟩
  | .inr (.inl j) => ![⟨0,-1,1,0⟩,⟨-1,0,1,0⟩,⟨-1,1,0,0⟩] j.val
  | .inr (.inr j) => ![⟨ω,ω^2,1,0⟩,⟨ω^2,ω,1,0⟩] j.val

theorem tag (i : Idx a b c A B C) (ω s : ℂ) (hs : s ≠ 0) :
    let v := row ω i
    Kind ω i (v.x*s) (v.y*s) (v.z*s) (v.t*s) := by
  rcases i with i|⟨⟨j,h⟩|⟨j,h⟩⟩
  · simpa [row,Kind] using hs
  · fin_cases j <;> simp [row,Kind]
  · fin_cases j <;> simp [row,Kind,mul_comm s]

theorem equations (d : Data a b c ω) (i : Idx a b c A B C) :
    let v := row ω i
    Eqn a A v.x v.y v.z v.t ∧ Eqn b B v.x v.y v.z v.t ∧ Eqn c C v.x v.y v.z v.t ∧
      (v.x ≠ 0 ∨ v.y ≠ 0 ∨ v.z ≠ 0 ∨ v.t ≠ 0) := by
  rcases i with i|i
  · obtain ⟨ea,eb,ec⟩ := i.property
    simp [row,Eqn,ea,eb,ec]
  let v := row ω (.inr i : Idx a b c A B C)
  have nz : v.x ≠ 0 ∨ v.y ≠ 0 ∨ v.z ≠ 0 := by
    rcases i with ⟨j,h⟩ | ⟨j,h⟩ <;> fin_cases j <;> simp [v,row]
  have ht : v.t = 0 := by
    rcases i with ⟨j,h⟩ | ⟨j,h⟩ <;> fin_cases j <;> simp [v,row]
  have he : v.x^a+v.y^a+v.z^a=0 ∧ v.x^b+v.y^b+v.z^b=0 ∧ v.x^c+v.y^c+v.z^c=0 := by
    apply (d.zeros _ _ _ nz).mpr
    rcases i with ⟨j,h⟩ | ⟨j,h⟩
    · left
      exact ⟨h,by fin_cases j <;> simp [v,row]⟩
    · right
      exact ⟨h,by fin_cases j <;> simp [v,row]⟩
  change Eqn a A v.x v.y v.z v.t ∧ Eqn b B v.x v.y v.z v.t ∧ Eqn c C v.x v.y v.z v.t ∧ _
  obtain ⟨ea,eb,ec⟩ := he
  simp only [Eqn,ht,zero_pow d.ha.ne',zero_pow (d.ha.trans d.ab).ne',
    zero_pow (d.ha.trans (d.ab.trans d.bc)).ne',mul_zero,ea,eb,ec,true_and]
  exact nz.imp_right (Or.imp_right Or.inl)

private theorem cube_ne (d : Data a b c ω) : ω ≠ 0 ∧ ω ≠ ω^2 := by
  have nw : ω ≠ 0 := by
    intro h
    have e := d.hw
    rw [h] at e
    norm_num at e
  refine ⟨nw,fun h => d.nw ?_⟩
  apply mul_left_cancel₀ nw
  rw [mul_one,← sq,h.symm]

private theorem mixed (d : Data a b c ω) (i : CoordIdx a b c) (j : CubeIdx a b c)
    (s r : ℂ) (hr : r ≠ 0) :
    let v := row ω (.inr (.inl i) : Idx a b c A B C)
    let w := row ω (.inr (.inr j) : Idx a b c A B C)
    v.x*s = w.x*r → v.y*s = w.y*r → v.z*s = w.z*r → False := by
  have hn := (cube_ne d).1
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,hj⟩ := j
  fin_cases i <;> fin_cases j <;> simp [row,hr,hn,Ne.symm hr]

theorem projective_inj (d : Data a b c ω) {i j : Idx a b c A B C} {s r : ℂ}
    (hs : s ≠ 0) (hr : r ≠ 0) :
    let v := row ω i
    let w := row ω j
    v.x*s = w.x*r → v.y*s = w.y*r → v.z*s = w.z*r → v.t*s = w.t*r → i=j := by
  intro v w hx hy hz ht
  rcases i with i|i <;> rcases j with j|j
  · change 1*s=1*r at ht
    simp only [one_mul] at ht
    subst r
    congr 1
    apply Subtype.ext
    exact Prod.ext (mul_right_cancel₀ hs hx)
      (Prod.ext (mul_right_cancel₀ hs hy) (mul_right_cancel₀ hs hz))
  · rcases j with ⟨j,h⟩|⟨j,h⟩ <;> fin_cases j <;> simp [v,w,row,hs] at ht
  · rcases i with ⟨i,h⟩|⟨i,h⟩ <;> fin_cases i <;> simp [v,w,row,Ne.symm hr] at ht
  rcases i with i|i <;> rcases j with j|j
  · obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    fin_cases i <;> fin_cases j <;> simp [v,w,row,hs,hr,Ne.symm hr] at hx hy hz ⊢
  · exact (mixed (A:=A) (B:=B) (C:=C) d i j s r hr hx hy hz).elim
  · exact (mixed (A:=A) (B:=B) (C:=C) d j i r s hs hx.symm hy.symm hz.symm).elim
  · obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    have h1 : s=r := by
      fin_cases i <;> fin_cases j <;> simpa [v,w,row] using hz
    subst r
    replace hx := mul_right_cancel₀ hs hx
    have h := (cube_ne d).2
    fin_cases i <;> fin_cases j <;> simp [v,w,row,h,Ne.symm h] at hx ⊢

end MSW.Recovery.Reps
