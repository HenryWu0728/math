module

public import MSW.DoubleMixed
public import MSW.DoubleField

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {A B L M : R} {a b l m : k}

omit [IsDomain R] in
private lemma refCube (h : 1+A*(1+2*L)+B*(1+2*M)=0)
    (g : 1+A^2*(1+2*L)+B^2*(1+2*M)=0) :
    A*B*(A-B)^3*(4*oddK A B L M) =
      (A-B)*(A-1)*(B-1)*((A+B-1)^2-4*A*B) := by
  let U := 1+2*L
  let V := 1+2*M
  have e : A*(A-B)*U=B-1 := by unfold U;linear_combination g-B*h
  have f : B*(A-B)*V=1-A := by unfold V;linear_combination A*h-g
  have hx := congrArg (fun r:R => r^3) e
  have hy := congrArg (fun r:R => r^3) f
  have hk : 4*oddK A B L M = 1+A^2*U^3+B^2*V^3 := by
    unfold oddK H U V
    linear_combination -g
  rw [hk]
  linear_combination B*hx + A*hy

lemma carryUnram (ab : a+b=1) :
    ∃ u : R, 1+D.lf a+D.lf b=2*u ∧ D.rd u^2=1+a*b ∧ D.Unram u := by
  obtain ⟨u,hu,ru⟩ := D.odd_carry ab
  refine ⟨u,hu,ru,Unram.half ?_⟩
  rw [← hu]
  exact (Teich.one.unram.add (D.unram_lift a)).add (D.unram_lift b)

lemma refPoint (ab : a+b=1) (ha : a≠0) (hb : b≠0)
    (f : (a*l+b*m)^2=1+a*b) (g : (a^2*l+b^2*m)^2=1+a^2*b^2) :
    ∃ L M, D.Unram L ∧ D.Unram M ∧ D.rd L=l ∧ D.rd M=m ∧
      1+(D.lf a)^2*(1+2*L)+(D.lf b)^2*(1+2*M)=0 ∧
      (4:R) ∣ oddK (D.lf a) (D.lf b) L M := by
  let A := D.lf a
  let B := D.lf b
  obtain ⟨u,hu,ru,uu⟩ := carryUnram D ab
  obtain ⟨v,hv,rv,uv⟩ := carryUnram D (Window.frob_one ab 1)
  change 1+D.lf (a^2)+D.lf (b^2)=2*v at hv
  rw [map_pow,map_pow] at hv
  change 1+A^2+B^2=2*v at hv
  change 1+A+B=2*u at hu
  have ua := D.unram_lift a
  have ub := D.unram_lift b
  have uc : D.Unram (A-B) := ua.sub ub
  have hc : D.rd (A-B) ≠ 0 := by
    rw [map_sub,rd_lf,rd_lf]
    grind
  have hA : D.rd (A*(A-B)) ≠ 0 := by rw [map_mul,rd_lf]; exact mul_ne_zero ha hc
  have hB : D.rd (B*(A-B)) ≠ 0 := by rw [map_mul,rd_lf]; exact mul_ne_zero hb hc
  obtain ⟨L,hL⟩ := ((D.un _).mp hA).dvd (a:=B*u-v)
  obtain ⟨M,hM⟩ := ((D.un _).mp hB).dvd (a:=v-A*u)
  have ul : D.Unram L := by
    apply Unram.unit_div (y:=A*(A-B)) _ (ua.mul uc) hA
    rw [mul_comm,← hL]
    exact (ub.mul uu).sub uv
  have um : D.Unram M := by
    apply Unram.unit_div (y:=B*(A-B)) _ (ub.mul uc) hB
    rw [mul_comm,← hM]
    exact uv.sub (ua.mul uu)
  have d0 := ((D.un _).mp hc).ne_zero
  have h : 1+A*(1+2*L)+B*(1+2*M)=0 := by
    apply mul_left_cancel₀ d0
    linear_combination (A-B)*hu-2*hL-2*hM
  have j : 1+A^2*(1+2*L)+B^2*(1+2*M)=0 := by
    apply mul_left_cancel₀ d0
    linear_combination (A-B)*hv-2*A*hL-2*B*hM
  have e₁ : D.rd u=a*l+b*m := by
    apply (frobenius k 2).injective
    exact ru.trans f.symm
  have e₂ : D.rd v=a^2*l+b^2*m := by
    apply (frobenius k 2).injective
    exact rv.trans g.symm
  refine ⟨L,M,ul,um,?_,?_,j,?_⟩
  · apply mul_left_cancel₀ hA
    have el := congrArg D.rd hL
    simp only [A,B,map_mul,map_sub,rd_lf,e₁,e₂] at el ⊢
    linear_combination -el - a*(a-b)*l*CharTwo.two_eq_zero (R:=k)
  · apply mul_left_cancel₀ hB
    have em := congrArg D.rd hM
    simp only [A,B,map_mul,map_sub,rd_lf,e₁,e₂] at em ⊢
    linear_combination -em - b*(a-b)*m*CharTwo.two_eq_zero (R:=k)
  · obtain ⟨w,hw,_⟩ := D.discriminant ab
    have hz := refCube h j
    change (A+B-1)^2-4*A*B=16*w at hw
    rw [hw] at hz
    have hdet : D.rd (A*B*(A-B)^3)≠0 := by
      rw [map_mul,map_mul,rd_lf,rd_lf,map_pow]
      exact mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hc)
    apply ((D.un _).mp hdet).dvd_mul_left.mp
    refine ⟨(A-B)*(A-1)*(B-1)*w,?_⟩
    have h4 : (4:R) ≠ 0 := by
      rw [show (4:R)=2*2 by ring]; exact mul_ne_zero D.at_two.ne D.at_two.ne
    apply mul_left_cancel₀ h4
    change 4*(A*B*(A-B)^3*oddK A B L M)=_
    linear_combination hz

end MSW.Place.Double
