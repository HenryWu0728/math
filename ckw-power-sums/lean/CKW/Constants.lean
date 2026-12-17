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

theorem constants (g : Probe p) (hz : D.Lo f.val (D.prec f.s)) (ht : D.Lo p.T D.e) :
    ∃ (z : k) (v : R), g.val=3*v ∧ D.tr D.cut v=D.co D.cut_le z := by
  have ha := f.large (hz.down (D.pair_bound le_rfl)) ht
  obtain ⟨L,hl⟩ := D.at_three.dvd ht
  obtain ⟨M,hm⟩ := D.at_three.dvd (p.U_lo ht le_rfl)
  obtain ⟨a,ha',u,hu,_⟩ := D.lift_sum p.h
  obtain ⟨b,y,hy,hy'⟩ := f.div_value hl hm
  obtain ⟨c,v,hv,hv'⟩ := g.div_value hl hm
  have hy0 : D.tr D.cut y=0 := (D.at_three.cancel (by rw [← hy]; exact hz.down (D.cut_bound _))).vanish
  let F := D.co D.cut_le
  have val {p : R} {z : k} (h : D.tr D.e p = D.C z) : D.tr D.cut p = F z :=
    ((D.same.mp (show D.tr D.e p = D.tr D.e (D.lf z) from h)).down D.cut_le).eq
  have cut {p : R} {z : k} (dx dy : k)
      (h : D.tr D.e p = D.C z + D.tr D.e L*D.C dx - D.tr D.e M*D.C dy) :
      D.tr D.cut p = F z + D.tr D.cut L*F dx - D.tr D.cut M*F dy := by
    have e : D.tr D.e p = D.tr D.e (D.lf z+L*D.lf dx-M*D.lf dy) := by
      rw [map_sub,map_add,map_mul,map_mul];exact h
    rw [((D.same.mp e).down D.cut_le).eq,map_sub,map_add,map_mul,map_mul];rfl
  have ey := cut _ _ hy'
  have ev := cut _ _ hv'
  have ha0 : a+L+M=0 := by
    apply mul_left_cancel₀ D.at_three.ne
    rw [mul_add,mul_add,← ha',← hl,← hm,mul_zero];exact p.eqn
  have eq := congrArg (D.tr D.cut) ha0
  rw [map_add,map_add,val hu,map_zero] at eq
  rw [hy0] at ey
  have hn : f.dx+f.dy ≠ 0 := by
    rw [dx,dy,mul_assoc,mul_assoc,← sub_eq_add_neg,← mul_sub]
    exact mul_ne_zero f.nn (f.det ha)
  let l := (-b-u*f.dy)*(f.dx+f.dy)⁻¹
  have hL : D.tr D.cut L=F l := by
    have H : (F f.dx+F f.dy)*F (f.dx+f.dy)⁻¹=1 := by
      rw [← map_add,← map_mul,mul_inv_cancel₀ hn,map_one]
    unfold l
    rw [map_mul,map_sub,map_neg,map_mul]
    linear_combination F (f.dx+f.dy)⁻¹*(F f.dy*eq-ey)-D.tr D.cut L*H
  have hM : D.tr D.cut M=F (-u-l) := by
    rw [map_sub,map_neg];linear_combination eq-hL
  refine ⟨c+l*g.dx-(-u-l)*g.dy,v,hv,?_⟩
  change D.tr D.cut v = F _
  simp only [ev,hL,hM,map_sub,map_add,map_mul]
