module

public import CKW.Large

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical
namespace Probe
variable {p} (f : Probe p)

theorem div_value {L M : R} (hl : p.T=3*L) (hm : p.U=3*M) :
    ∃ (z : k) (v : R), f.val=3*v ∧
      D.tr D.e v = D.C z + D.tr D.e L*D.C f.dx - D.tr D.e M*D.C f.dy := by
  have ht : D.Lo p.T D.e := hl ▸ D.at_three.lo.right L
  have hu : D.Lo p.U D.e := hm ▸ D.at_three.lo.right M
  have x := linear_R (a:=D.lf f.a) (n:=f.N) (show D.Lo p.z D.e from ht.right _)
  have y := linear_R (a:=D.lf f.b) (n:=f.N) (show D.Lo p.w D.e from hu.right _)
  obtain ⟨w,hw,z,hz,_⟩ := D.lift_sum f.h
  let b := w+L*(f.N*(D.lf f.a*D.lf p.A⁻¹))+M*(f.N*(D.lf f.b*D.lf p.B⁻¹))
  have eq : D.tr (D.e*2) (p.eval f.a f.b f.N)=D.tr (D.e*2) (3*b) := by
    rw [eval,map_add,map_add,x,y,← map_add,← map_add,Chart.z,Chart.w,hl,hm]
    congr 1;unfold b;linear_combination hw
  have h : D.Lo (f.val-3*b) (D.e*2) := by
    apply D.same.mp
    exact f.fine.eq.trans eq
  obtain ⟨a,ha⟩ := D.at_three.dvd (h.down (by omega))
  have ha' := (D.at_three.cancel (m:=D.e) (y:=a) (by rw [← ha];exact h.down (by omega))).vanish
  refine ⟨z,b+a,by linear_combination ha,?_⟩
  rw [map_add,ha',add_zero]
  unfold b dx dy
  simp only [map_add,map_mul,map_natCast,map_neg,D.to_co (le_refl D.e),hz]
  unfold Place.C;ring

theorem constants (g : Probe p) (hz : f.val=0) (ht : D.Lo p.T D.e) :
    ∃ (z : k) (v : R), g.val=3*v ∧ D.tr D.e v=D.C z := by
  have ha := f.large hz ht
  obtain ⟨L,hl⟩ := D.at_three.dvd ht
  obtain ⟨M,hm⟩ := D.at_three.dvd (p.U_lo ht le_rfl)
  obtain ⟨a,ha',u,hu,_⟩ := D.lift_sum p.h
  obtain ⟨b,y,hy,hy'⟩ := f.div_value hl hm
  obtain ⟨c,v,hv,hv'⟩ := g.div_value hl hm
  have hy0 : y=0 := mul_left_cancel₀ D.at_three.ne (by rw [← hy,hz,mul_zero])
  have ha0 : a+L+M=0 := by
    apply mul_left_cancel₀ D.at_three.ne
    rw [mul_add,mul_add,← ha',← hl,← hm,mul_zero];exact p.eqn
  have eq := congrArg (D.tr D.e) ha0
  rw [map_add,map_add,hu,map_zero] at eq
  rw [hy0,map_zero] at hy'
  have hn : f.dx+f.dy ≠ 0 := by
    rw [dx,dy,mul_assoc,mul_assoc,← sub_eq_add_neg,← mul_sub]
    exact mul_ne_zero f.nn (f.det ha)
  let l := (-b-u*f.dy)*(f.dx+f.dy)⁻¹
  have hL : D.tr D.e L=D.C l := by
    have H : (D.C f.dx+D.C f.dy)*D.C (f.dx+f.dy)⁻¹=1 := by
      rw [← map_add,← map_mul,mul_inv_cancel₀ hn,map_one]
    unfold l
    rw [map_mul,map_sub,map_neg,map_mul]
    linear_combination D.C (f.dx+f.dy)⁻¹*(D.C f.dy*eq-hy')-D.tr D.e L*H
  have hM : D.tr D.e M=D.C (-u-l) := by
    rw [map_sub,map_neg];linear_combination eq-hL
  refine ⟨c+l*g.dx-(-u-l)*g.dy,v,hv,?_⟩
  simp only [hv',hL,hM,map_sub,map_add,map_mul]
