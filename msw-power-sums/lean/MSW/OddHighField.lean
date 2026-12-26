module

public import MSW.OddHighDigit

@[expose] public section

/-! Interpolation of the binary equations in characteristic two. -/
noncomputable section
namespace MSW.Place
variable {k : Type*} [Field k] [CharP k 2]

def highP (x y a : k) := (1+x^2+y^2)*a^2+a+1+y^2

private theorem high_sum {x y a e : k} (ha : OddQ x y a) (he : OddQ x y e)
    (ne : a ≠ e) : (1+x^2+y^2)*(a+e)=1 := by
  unfold OddQ at *
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  grind

private theorem high_step {x y l m a r z : k} (ha : OddQ x y a)
    (h : highT x y l m a = z*(a+r)^2) :
    (highT x y l m r+(1+x*y)*highP x y r) =
      (z+(l+m+1+x*y)+(1+x*y)*(1+x^2+y^2))*(a+r)^2 := by
  unfold highT highP OddQ at *
  grind

private theorem high_interp {x y l m a e r z w : k} (ha : OddQ x y a)
    (he : OddQ x y e) (ne : a ≠ e)
    (h : highT x y l m a = z*(a+r)^2) (g : highT x y l m e = w*(e+r)^2) :
    highT x y l m r = (1+x*y)*highP x y r + (z+w)*highP x y r^2 := by
  let u := highP x y r
  let t := highT x y l m r+(1+x*y)*u
  let d := (l+m+1+x*y)+(1+x*y)*(1+x^2+y^2)
  let C := 1+x^2+y^2
  have step {a z : k} (ha : OddQ x y a) (h : highT x y l m a = z*(a+r)^2) :
      t*(C*(a+r)+1)^2=(z+d)*u^2 := by
    have p : u = (a+r)*(C*(a+r)+1) := by unfold u highP C; unfold OddQ at ha; grind
    have v : t=(z+d)*(a+r)^2 := by
      unfold t u d
      rw [high_step ha h]
      ring
    rw [p,v,mul_pow]
    ring
  have sum := high_sum ha he ne
  have one : (C*(a+r)+1)^2+(C*(e+r)+1)^2=1 := by
    unfold C
    grind
  have tt : t=(z+w)*u^2 := by
    rw [←mul_one t,←one,mul_add,step ha h,step he g]
    grind
  change highT x y l m r = (1+x*y)*u+(z+w)*u^2
  unfold t at tt
  grind

structure HighData (x y l m a e r s i j h : k) : Prop where
  rs : r+s=1
  cy : 1+r*s=0
  ne : a ≠ e
  ha : OddQ x y a
  he : OddQ x y e
  h0 : r*H x+s*H y=0
  ta : highT x y l m a = (i*(a*H x+(1+a)*H y))^2
  te : highT x y l m e = (j*(e*H x+(1+e)*H y))^2
  tr : highT x y l m r = s*x^3+r*y^3+H x*H y+(h*(r*H x^2+s*H y^2))^2+x*y

variable {x y l m a e r s i j h : k}

theorem HighData.theta (d : HighData x y l m a e r s i j h) :
    ∃ t, x=s*t+r*t^2 ∧ y=r*t+s*t^2 ∧
      H x=s*(t+t^4) ∧ H y=r*(t+t^4) ∧
      t^3*(t+t^4)+(i^2+j^2)*(t+t^4)^2*t^8+h^2*(t+t^4)^4=0 := by
  obtain ⟨rs,cy,ne,ha,he,h0,ta,te,tr⟩ := d
  let t := s*x+r*y
  let W := t+t^4
  unfold H at h0
  have lx : x=s*t+r*t^2 := by unfold t; grind
  have ly : y=r*t+s*t^2 := by unfold t; grind
  have hx : H x=s*W := by unfold H W; grind
  have hy : H y=r*W := by unfold H W; grind
  refine ⟨t,lx,ly,hx,hy,?_⟩
  have p : highP x y r=t^4 := by unfold highP; grind
  have u : highT x y l m r=(1+x*y)*t^4+(i^2*W^2+j^2*W^2)*(t^4)^2 := by
    rw [←p]
    apply high_interp ha he ne
    · rw [ta,hx,hy]; grind
    · rw [te,hx,hy]; grind
  have g : x*y=t^2+t^3+t^4 := by grind
  have f : s*x^3+r*y^3=t^3+t^4+t^6 := by grind
  have r1 : H x*H y=W^2 := by rw [hx,hy]; grind
  have r2 : r*H x^2+s*H y^2=W^2 := by rw [hx,hy]; grind
  rw [f,r1,r2,g] at tr
  rw [g] at u
  change t^3*W+(i^2+j^2)*W^2*t^8+h^2*W^4=0
  have v := tr.symm.trans u
  clear * - v
  unfold W at *
  grind

end MSW.Place
