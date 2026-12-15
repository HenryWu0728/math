import Pairs
namespace TraceIndex
variable {S : Semigroup} {x y e v i j : Nat}

def SumSet (P Q : Nat → Prop) (x : Nat) := ∃ u v, P u ∧ Q v ∧ x=u+v

def RadLayer (S : Semigroup) : Nat → Nat → Prop
  | 0 => Over S
  | i+1 => SumSet (Rad S) (RadLayer S i)

theorem rad_over (hx : RadLayer S v x) : Over S x := by
  induction v generalizing x with
  | zero => exact hx
  | succ v ih =>
    obtain ⟨u,w,hu,hw,rfl⟩ := hx
    exact over_add hu.1 (ih hw)

theorem rad_up (hx : RadLayer S v x) (hy : Over S y) : RadLayer S v (x+y) := by
  cases v with
  | zero => exact over_add hx hy
  | succ v =>
    obtain ⟨u,w,hu,hw,rfl⟩ := hx
    exact ⟨u+y,w,⟨over_add hu.1 hy,by have := hu.2; omega⟩,hw,by omega⟩

theorem rad_agree (hv : 1≤v) : RadLayer S v x ↔ RadPow S v x := by
  induction v generalizing x with
  | zero => omega
  | succ v ih =>
    constructor
    · rintro ⟨u,w,hu,hw,rfl⟩
      by_cases h : v=0
      · subst v
        have hh : Rad S (u+w) := ⟨over_add hu.1 hw,by have := hu.2; omega⟩
        exact RadPow.step (x:=u+w) (y:=0) hh RadPow.zero
      exact .step hu ((ih (by omega)).mp hw)
    intro h
    cases h with
    | @step u w _ hu hw =>
      refine ⟨u,w,hu,?_,rfl⟩
      by_cases h : v=0
      · subst v; cases hw; exact over_h S.zero
      exact (ih (by omega)).mpr hw

theorem deep_set : Deep S x ↔ SumSet (M S) (Extended S) x := by
  constructor
  · rintro ⟨u,w,n,t,hu,hw,ht,he⟩
    exact ⟨u,w+t,hu,⟨w,t,hw,⟨_,power_of_sum ht⟩,rfl⟩,by omega⟩
  rintro ⟨u,w,hu,⟨r,s,hr,⟨n,t,h,ht,hh,eq⟩,ew⟩,ex⟩
  exact ⟨u+h,r,n,t,⟨S.add hu.1 hh,by have := hu.2; omega⟩,hr,ht,by omega⟩

theorem principal_ext (pr : Principal S e) (hx : Extended S x) :
    ∃ t, Over S t ∧ x=e+t := by
  obtain ⟨u,w,hu,hw,ex⟩ := hx
  obtain ⟨t,ht,et⟩ := pr _ hu
  exact ⟨_,over_add ht hw,by omega⟩

theorem lift_reduced (he : LeastPos S e) (hv : 1≤v)
    (h : Surj S e v) (hx : Over S x) : M S (e+x) ∨ RadLayer S v x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hi : ∃ y, Over S y ∧ x=y+e
    · obtain ⟨y,hy,rfl⟩ := hi
      have hm := he.1
      rcases ih y (by have := hm.2; omega) hy with m|u
      · left
        rw [Nat.add_comm y e]
        exact ⟨S.add hm.1 m.1,by have := hm.2; omega⟩
      exact .inr (rad_up u (over_h hm.1))
    by_cases hr : RadLayer S v x
    · exact .inr hr
    exact .inl (h x ⟨hx,hi⟩ (fun hh => hr ((rad_agree hv).mpr hh)))

def LiftEquation (S : Semigroup) (v : Nat) :=
  ∀ t, Extended S t ↔ M S t ∨ Deep S t ∨ SumSet (M S) (RadLayer S v) t

theorem lift_equation (he : LeastPos S e) (pr : Principal S e) (hv : 1≤v) :
    LiftEquation S v ↔ Surj S e v := by
  constructor
  · intro eq x hx hn
    rcases (eq (e+x)).mp ⟨e,x,he.1,hx.1,rfl⟩ with m|hd|⟨u,w,hu,hw,ex⟩
    · exact m
    · obtain ⟨u,w,hu,hw,ex⟩ := deep_set.mp hd
      obtain ⟨y,hy,ey⟩ := pr _ hu
      obtain ⟨z,hz,ez⟩ := principal_ext pr hw
      exact False.elim (hx.2 ⟨_,over_add hy hz,by omega⟩)
    obtain ⟨y,hy,ey⟩ := pr _ hu
    exact False.elim (hn ((rad_agree hv).mp (by rw [show x=w+y by omega]; exact rad_up hw hy)))
  intro h t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := principal_ext pr ht
    rcases lift_reduced he hv h hx with hm|hr
    · exact .inl hm
    exact .inr (.inr ⟨_,_,he.1,hr,rfl⟩)
  rintro (m|hd|⟨u,w,hu,hw,et⟩)
  · exact ⟨t,0,m,over_h S.zero,rfl⟩
  · obtain ⟨u,w,hu,hw,et⟩ := deep_set.mp hd
    rw [et,Nat.add_comm]
    exact extended_add hw (over_h hu.1)
  exact ⟨_,_,hu,rad_over hw,et⟩

end TraceIndex
