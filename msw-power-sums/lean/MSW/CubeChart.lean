module

public import MSW.CubeElim
public import MSW.CubeModel

/-! Identification of the local rings in the chart Z=1. -/

@[expose] public section
noncomputable section

namespace MSW.Cube

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {f : R →ₐ[ℂ] ℂ} {x y u v t : R}
  {A B C w D E S : ℂ} {a b c d e s : ℕ}
local notation "ι" => algebraMap ℂ R

lemma roots_at (hw : w^3=1) (hn : w≠1) (hd : d%3≠0) : Roots (w^d) ((w^2)^d) := by
  rw [pow_right_comm w 2 d,pow_three hw d]
  have r := roots hw hn
  rcases show d%3=1 ∨ d%3=2 by omega with h|h
  · rw [h,pow_one]
    exact r
  · rw [h,r.sq']
    exact r.swap

lemma same (hw : w^3=1) (hd : d%3=e%3) :
    Eqn (w^e) ((w^2)^e) u v t e E ↔ Eqn (w^d) ((w^2)^d) u v t e E := by
  rw [pow_right_comm w 2 d,pow_right_comm w 2 e,pow_three hw d,pow_three hw e,hd]

lemma other (hw : w^3=1) (hn : w≠1) (hd : d%3≠0) (hs : s%3≠0) (h : d%3≠s%3) :
    Eqn (w^s) ((w^2)^s) u v t s S ↔ Eqn ((w^2)^d) (w^d) u v t s S := by
  rw [pow_right_comm w 2 d,pow_right_comm w 2 s,pow_three hw d,pow_three hw s]
  have r := roots hw hn
  rcases show (d%3=1 ∧ s%3=2) ∨ (d%3=2 ∧ s%3=1) by omega with ⟨hd,hs⟩|⟨hd,hs⟩ <;>
    rw [hd,hs,pow_one,r.sq']

lemma scale {z : R} {W : ℂ} (hw : W≠0) (hz : f z=W) :
    ∃ u : R, f u = 0 ∧ z = ι W*(1+u) := by
  refine ⟨ι W⁻¹*z-1,?_,?_⟩
  · simp [hz,hw]
  · rw [add_sub_cancel,←mul_assoc,←map_mul,mul_inv_cancel₀ hw,map_one,one_mul]

lemma scaled (p : Chart a b c A B C w (w^2) x y t) (hw : w≠0) (fx : f x=w) (fy : f y=w^2) :
    ∃ u v : R, f u = 0 ∧ f v = 0 ∧ x = ι w*(1+u) ∧ y = ι (w^2)*(1+v) ∧
      Eqn (w^a) ((w^2)^a) u v t a A ∧ Eqn (w^b) ((w^2)^b) u v t b B ∧
      Eqn (w^c) ((w^2)^c) u v t c C := by
  obtain ⟨u,fu,hx⟩ := scale hw fx
  obtain ⟨v,fv,hy⟩ := scale (pow_ne_zero _ hw) fy
  refine ⟨u,v,fu,fv,hx,hy,chart_eq.mpr ?_,chart_eq.mpr ?_,chart_eq.mpr ?_⟩
  · rw [←hx,←hy,p.ea]
  · rw [←hx,←hy,p.eb]
  · rw [←hx,←hy,p.ec]

lemma repeated_test (r : Roots A B) (hd : 0<d) (hu : u^2=0) (ht : t^d=0) :
    Eqn A B u (-(ι B*u)) t d D := by
  rw [Eqn.linear r hd hu (by simp [mul_pow,hu]),line_same r rfl,ht,mul_zero]

lemma singleton_test (r : Roots A B) (hs : 0<s) (hu : u^2=0) :
    Eqn B A u (-(ι B*u)) t s S ↔ u=ι ((S/s)/(B-1)) * t^s := by
  rw [Eqn.linear r.swap hs hu (by simp [mul_pow,hu]),line_other r rfl]
  have h : IsUnit (ι (B-1)) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr r.ne)).map ι
  have e : ι (B-1) * (ι ((S/s)/(B-1)) * t^s) = ι (S/s) * t^s := by
    rw [←mul_assoc,←map_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr r.ne)]
  exact ⟨fun h' => h.mul_left_cancel (h'.trans e.symm),fun h' => by rw [h',e]⟩

lemma uniform (p : Chart a b c A B C w (w^2) x y t) (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hw : w^3=1) (hn : w≠1) (ha3 : a%3≠0) (hab3 : a%3=b%3) (hbc3 : b%3=c%3)
    (hA : A≠0) (h : ∀ z, f z ≠ 0 → IsUnit z) (fx : f x=w) (fy : f y=w^2) (ft : f t=0) :
    Module.finrank ℂ R = 2*a ∧ (∀ k : ℕ, t^k=0 ↔ a≤k) := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have r := roots_at hw hn ha3
  obtain ⟨u,v,fu,fv,hx,hy,ea,eb,ec⟩ := scaled p hw0 fx fy
  let U := ι (w^a)*u + ι ((w^2)^a)*v
  have hU : U = ι (w^a)*u + ι ((w^2)^a)*v := rfl
  have hb := ha.trans hab
  have hc := hb.trans hbc
  rw [same hw hab3] at eb
  rw [same hw (hab3.trans hbc3)] at ec
  obtain ⟨ta,hu,he⟩ := one_residue r h ft (ea.repeated r ha fu fv hU)
    (eb.repeated r hb fu fv hU) (ec.repeated r hc fu fv hU) ha hab hbc hA
  have ev := express r hU
  rw [he,mul_zero,zero_sub] at ev
  rw [ev] at hy
  rw [mul_comm 2 a]
  apply model_equiv p hw0 hx hy ha (by decide : 0<2) ta (s:=0) (σ:=0) (by simpa using hu)
  intro L _ _ z T ht hz
  simp only [map_zero,zero_mul,sub_zero] at hz
  exact ⟨hz,repeated_test r ha hz ht,(same hw hab3).mpr (repeated_test r hb hz
    (pow_eq_zero_of_le hab.le ht)),(same hw (hab3.trans hbc3)).mpr
    (repeated_test r hc hz (pow_eq_zero_of_le (hab.trans hbc).le ht))⟩


lemma two_residues (p : Chart d e s D E S w (w^2) x y t) (hd : 0<d) (de : d<e) (hs : 0<s)
    (hw : w^3=1) (hn : w≠1) (hd3 : d%3≠0) (hs3 : s%3≠0)
    (hde3 : d%3=e%3) (hds3 : d%3≠s%3) (hD : D≠0) (hS : 2*s≤d → S≠0)
    (hg : 2*s=d → D / d ≠ ((d:ℂ)-e)/6 * (S/s)^2)
    (h : ∀ z, f z ≠ 0 → IsUnit z) (fx : f x=w) (fy : f y=w^2) (ft : f t=0) :
    Module.finrank ℂ R = min d (2*s) ∧ (∀ k : ℕ, t^k=0 ↔ min d (2*s)≤k) := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have r := roots_at hw hn hd3
  obtain ⟨u,v,fu,fv,hx,hy,ed,ee,es⟩ := scaled p hw0 fx fy
  let U := ι (w^d)*u + ι ((w^2)^d)*v
  have hU : U = ι (w^d)*u + ι ((w^2)^d)*v := rfl
  have he := hd.trans de
  rw [same hw hde3] at ee
  rw [other hw hn hd3 hs3 hds3] at es
  obtain ⟨tm,hu,ez⟩ := different r h ft fu (ed.repeated r hd fu fv hU)
    (ee.repeated r he fu fv hU) (es.single r hs fu fv hU) hd hs de hD hS hg
  have ev := express r hU
  rw [ez,mul_zero,zero_sub] at ev
  rw [ev] at hy es
  have e := (singleton_test r hs hu).mp es
  have hm : 0<min d (2*s) := by omega
  have h2 : (u-ι ((S/s)/((w^2)^d-1))*t^s)^1=0 := by rw [pow_one,sub_eq_zero]; exact e
  suffices Module.finrank ℂ R = min d (2*s) * 1 ∧
      (∀ k : ℕ, t^k=0 ↔ min d (2*s)≤k) by simpa using this
  apply model_equiv p hw0 hx hy hm (by decide : 0<1) tm h2
  intro L _ _ z T ht hz
  rw [pow_one,sub_eq_zero] at hz
  have ht' : T^(s*2)=0 := pow_eq_zero_of_le (by omega) ht
  have hz' : z^2=0 := by rw [hz,mul_pow,←pow_mul T,ht',mul_zero]
  exact ⟨hz',repeated_test r hd hz' (pow_eq_zero_of_le (by omega) ht),
    (same hw hde3).mpr (repeated_test r he hz' (pow_eq_zero_of_le (by omega) ht)),
    (other hw hn hd3 hs3 hds3).mpr ((singleton_test r hs hz').mpr hz)⟩

lemma rotate (p : Chart a b c A B C w (w^2) x y t) : Chart b c a B C A w (w^2) x y t := by
  refine ⟨p.nx,p.ny,p.nt,p.eb,p.ec,p.ea,p.gen,?_⟩
  intro L _ _ u v T hu hv ht hb hc ha
  exact p.lift u v T hu hv ht ha hb hc

lemma swap_last (p : Chart a b c A B C w (w^2) x y t) : Chart a c b A C B w (w^2) x y t := by
  refine ⟨p.nx,p.ny,p.nt,p.ea,p.ec,p.eb,p.gen,?_⟩
  intro L _ _ u v T hu hv ht ha hc hb
  exact p.lift u v T hu hv ht ha hb hc

end MSW.Cube
