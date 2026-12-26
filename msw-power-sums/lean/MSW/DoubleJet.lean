module

public import MSW.DoubleRef

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {A B L M U V z z' : R} {a b l m w : k} {t : ℕ}

lemma constant {x : R} (h : D.Unram x) : D.tr D.e x=D.C (D.rd x) := (modTwo D h.two).eq

omit [CharP k 2] [PerfectRing k 2] in
lemma cancelFour {x : R} (h : (4:R) ∣ 2*x) : D.tr D.e x=0 := by
  rw [show (4:R)=2*2 by ring,mul_dvd_mul_iff_left D.at_two.ne] at h
  exact (modTwo D h).vanish

structure Jet (L U z : R) : Prop where
  un : D.Unram U
  res : D.rd U=D.rd L
  sq : (L-U)^2=2*z

lemma Jet.expand (h : Jet D L U z) : D.tr D.e L=D.C (D.rd L)+D.tr D.e (L-U) := by
  rw [map_sub,constant D h.un,h.res];ring

lemma Jet.diff (h : Jet D L U z) :
    D.tr D.e (L-U)=D.tr D.e (delta D L) := by
  rw [map_sub,constant D h.un,h.res,delta,map_sub];rfl

lemma Jet.joint (h : Jet D L U z) :
    D.tr D.e ((1+2*L)*H L^2)=D.C (H (D.rd L)^2) := by
  have h₁ : D.tr D.e (L-U)^2=0 := by
    rw [←map_pow,h.sq,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]
  simp only [map_mul,map_add,map_one,map_ofNat,CharTwo.two_eq_zero,zero_mul,
    add_zero,one_mul,H,map_pow]
  rw [h.expand D]
  simp only [add_sq,CharTwo.two_eq_zero,zero_mul,add_zero,h₁]

omit [CharP k 2] [PerfectRing k 2] in
lemma Jet.offset (h : Jet D L U z) :
    ∃ r, (1+2*L)*H L = (1+2*U)*H U + (L-U)+2*(z+H U*(L-U))+4*r := by
  refine ⟨U*(L-U)+U^2*(L-U)+z+3*U*z+(L-U)*z,?_⟩
  unfold H
  linear_combination (3+6*U+2*(L-U))*h.sq

lemma Jet.compare (f : Jet D L U z) (g : Jet D M V z') (hs : b≠0) (hw : b*w=a)
    (row : D.Lo (D.lf a * delta D L + D.lf b * delta D M) D.e) :
    D.tr D.e (M-V)=D.C w * D.tr D.e (L-U) ∧
      D.tr D.e z'=(D.C w)^2 * D.tr D.e z := by
  have h : D.tr D.e (M-V)=D.C w * D.tr D.e (L-U) := by
    have e := row.vanish
    rw [map_add,map_mul,map_mul,D.to_co le_rfl,D.to_co le_rfl,
      ← f.diff D,← g.diff D,← hw,map_mul] at e
    have hu : IsUnit (D.C b) := (isUnit_iff_exists_inv.mpr
      ⟨D.C (b⁻¹),by rw [← map_mul,mul_inv_cancel₀ hs,map_one]⟩)
    apply hu.mul_left_cancel
    change D.C b*D.tr D.e (M-V)=D.C b*(D.C w*D.tr D.e (L-U))
    rw [← mul_assoc]
    rw [← CharTwo.sub_eq_add] at e
    exact (sub_eq_zero.mp e).symm
  refine ⟨h,?_⟩
  have he : D.tr D.e (M-V)=D.tr D.e (D.lf w*(L-U)) := by rw [map_mul,h];rfl
  obtain ⟨r,hr⟩ := D.at_two.dvd (D.same.mp he)
  have hz : z' = (D.lf w)^2*z+2*((D.lf w)*(L-U)*r+r^2) := by
    apply mul_left_cancel₀ D.at_two.ne
    rw [← g.sq,show M-V=D.lf w*(L-U)+2*r by linear_combination hr]
    linear_combination (D.lf w)^2*f.sq
  rw [hz,map_add,map_mul,map_pow,map_mul,map_ofNat,CharTwo.two_eq_zero (R:=D.Layer D.e),zero_mul,add_zero]
  rfl

lemma Jet.ramified (f : Jet D L U z) (g : Jet D M V z') (hs : b≠0) (hw : b*w=a)
    (row : D.Lo (D.lf a * delta D L + D.lf b * delta D M) D.e)
    (te : t+t=D.e)
    (ne : ¬ (D.Lo (delta D L) (t+1) ∧ D.Lo (delta D M) (t+1))) :
    D.tr D.e (L-U) ≠ 0 := by
  intro e
  have e' := (f.compare D g hs hw row).1
  rw [e,mul_zero,g.diff D] at e'
  rw [f.diff D] at e
  have ep := D.ep
  exact ne ⟨(D.vanish.mp e).down (by omega),(D.vanish.mp e').down (by omega)⟩

lemma independent {a b : k} {z : R} (hz : D.rd z=0) (nz : D.tr D.e z ≠ 0)
    (e : D.C a+D.C b*D.tr D.e z=0) : a=0 ∧ b=0 := by
  have h : D.tr D.e (D.lf a+D.lf b*z)=0 := by rw [map_add,map_mul];exact e
  have ha : a=0 := by simpa [hz] using (D.vanish.mp h).red D.ep
  rw [ha,map_zero,zero_add] at e
  refine ⟨ha,?_⟩
  by_contra hb
  have hu : IsUnit (D.C b) := (isUnit_iff_exists_inv.mpr
    ⟨D.C (b⁻¹),by rw [← map_mul,mul_inv_cancel₀ hb,map_one]⟩)
  exact nz (hu.mul_left_cancel (e.trans (mul_zero _).symm))

end MSW.Place.Double
