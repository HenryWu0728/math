module

public import MSW.DoubleBase
public import MSW.MixedIntegral
public import MSW.BelowCyclo
public import MSW.TwoUnits
public import MSW.Global

@[expose] public section
noncomputable section
namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {x y : R} {a b c m e n t : ℕ}

theorem odd_base (hm : Odd m) (he : Odd e) (me : m<e) (hn : Even n) (np : 0<n)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (ze : S x y e=0) (zn : S x y n=0)
    (ht : 0<t) (te : t<D.e) (et : D.Ex (x-D.lf (D.rd x)) t)
    (ey : D.Ex (y-D.lf (D.rd y)) t) :
    (D.rd x^m)^3=1 ∧ (D.rd y^m)^3=1 ∧ (D.rd x^e)^3=1 ∧
    (D.rd y^e)^3=1 ∧ (D.rd x^n)^3=1 ∧ (D.rd y^n)^3=1 := by
  have xe : D.rd x^m=D.rd x^e := by
    by_contra ne
    exact te.not_ge (et.le (Double.modTwo D (D.odd_unram hm he zm ze ne).1.two))
  have ye := Below.partner D (x:=x) (y:=y) (a:=m) (b:=e) zm ze xe
  obtain ⟨j,d,nd,ed⟩ := Nat.exists_eq_pow_mul_and_not_dvd np.ne' 2 (by decide)
  have hd := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp nd)
  cases j with
  | zero =>
    rw [pow_zero,one_mul] at ed
    exact (nd (ed ▸ even_iff_two_dvd.mp hn)).elim
  | succ i =>
    subst n
    have cc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)=0 := by
      by_contra nc
      exact Window.noncyclo D hm he me hd hx hy zm ze zn nc ht et ey
    have cy : 1+D.rd x^m*D.rd y^m=0 := by
      rcases le_or_gt (t*2^(i+1)) D.e with le|gt
      · exact Window.low_cyclo D hm hd hx hy zm zn cc ht et ey le
      have exists_j : ∃ j : ℕ, D.e ≤ t*2^j := ⟨i+1,gt.le⟩
      let j := Nat.find exists_j
      have lt : j ≤ i+1 := Nat.find_min' exists_j gt.le
      have hi : D.e ≤ t*2^j := Nat.find_spec exists_j
      have jp : 0<j := by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz,pow_zero,mul_one] at hi
        omega
      have lo : t*2^(j-1)<D.e := lt_of_not_ge (Nat.find_min exists_j (show j-1<j by omega))
      have eq : 2^(i+1)*d = 2^(j-1+1)*(2^(i+1-j)*d) := by
        rw [Nat.sub_add_cancel jp,←mul_assoc,←pow_add,Nat.add_sub_of_le lt]
      rw [eq] at zn cc
      exact Window.high D hm he me hx hy zm ze zn (Nat.mul_pos (by positivity) hd.pos) cc ht et ey lo
        (by rwa [Nat.sub_add_cancel jp])
    obtain ⟨a,b,_⟩ := D.odd_cube (D.odd_sum zm) cy
    obtain ⟨r,s,_⟩ := D.odd_cube (D.odd_sum zn) cc
    exact ⟨a,b,xe ▸ a,ye ▸ b,r,s⟩

theorem mixed_residue (d : CKW.Degrees a b c) (ev : 2 ∣ a*b*c)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (za : S x y a=0) (zb : S x y b=0) (zc : S x y c=0)
    (nt : ¬∃ j : ℕ, 0<j ∧ x^j=1 ∧ y^j=1) : D.rd x^3=1 ∧ D.rd y^3=1 := by
  have bp := d.ap.trans d.ab
  have cp := bp.trans d.bc
  have ac := d.ab.trans d.bc
  have oa : Odd a ∨ Odd b ∨ Odd c := by
    by_contra! h
    have h2 := Nat.dvd_gcd (Nat.dvd_gcd (even_iff_two_dvd.mp h.1) (even_iff_two_dvd.mp h.2.1))
      (even_iff_two_dvd.mp h.2.2)
    rw [d.gcd] at h2
    omega
  by_cases ux : (2:R) ∣ x-D.lf (D.rd x)
  · have uy : (2:R) ∣ y-D.lf (D.rd y) := by
      apply D.at_two.dvd
      rcases oa with ha|hb|hc
      · exact D.depth_move ha hy za le_rfl (Double.modTwo D ux)
      · exact D.depth_move hb hy zb le_rfl (Double.modTwo D ux)
      · exact D.depth_move hc hy zc le_rfl (Double.modTwo D ux)
    exact (D.integral_cyclo d ev x y hx hy za zb zc ux uy).resolve_left nt
  obtain ⟨t,ht,te,et,ey⟩ : ∃ t, 0<t ∧ t<D.e ∧
      D.Ex (x-D.lf (D.rd x)) t ∧ D.Ex (y-D.lf (D.rd y)) t := by
    rcases oa with ha|hb|hc
    · exact D.low_pair ha hx hy za ux
    · exact D.low_pair hb hx hy zb ux
    · exact D.low_pair hc hx hy zc ux
  have finish {u v w : ℕ} (gc : (u.gcd v).gcd w=1)
      (p : (D.rd x^u)^3=1 ∧ (D.rd y^u)^3=1 ∧ (D.rd x^v)^3=1 ∧
        (D.rd y^v)^3=1 ∧ (D.rd x^w)^3=1 ∧ (D.rd y^w)^3=1) :
      D.rd x^3=1 ∧ D.rd y^3=1 := by
    obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩ := p
    have f {z : k} (h : (z^u)^3=1) (g : (z^v)^3=1) (j : (z^w)^3=1) : z^3=1 := by
      rw [←pow_one (z^3),←gc,pow_gcd_eq_one,pow_gcd_eq_one]
      exact ⟨⟨by rw [pow_right_comm,h],by rw [pow_right_comm,g]⟩,by rw [pow_right_comm,j]⟩
    exact ⟨f a₁ b₁ c₁,f a₂ b₂ c₂⟩
  have acb : (a.gcd c).gcd b=1 := by rw [Nat.gcd_assoc,Nat.gcd_comm c b,←Nat.gcd_assoc,d.gcd]
  have bac : (b.gcd a).gcd c=1 := by rw [Nat.gcd_comm b a,d.gcd]
  have bca : (b.gcd c).gcd a=1 := by rw [Nat.gcd_comm,←Nat.gcd_assoc,d.gcd]
  have cab : (c.gcd a).gcd b=1 := by rw [Nat.gcd_comm c a,acb]
  rcases Nat.even_or_odd a with ha|ha <;> rcases Nat.even_or_odd b with hb|hb <;>
    rcases Nat.even_or_odd c with hc|hc
  · simp [Nat.not_odd_iff_even.mpr ha,Nat.not_odd_iff_even.mpr hb,Nat.not_odd_iff_even.mpr hc] at oa
  · exact finish cab ((D.two_even_base hc ha hb d.ap bp d.ab.ne x y hx hy zc za zb ht et ey).resolve_left nt)
  · exact finish bac ((D.two_even_base hb ha hc d.ap cp ac.ne x y hx hy zb za zc ht et ey).resolve_left nt)
  · exact finish bca (D.odd_base hb hc d.bc ha d.ap hx hy zb zc za ht te et ey)
  · exact finish d.gcd ((D.two_even_base ha hb hc bp cp d.bc.ne x y hx hy za zb zc ht et ey).resolve_left nt)
  · exact finish acb (D.odd_base ha hc ac hb bp hx hy za zc zb ht te et ey)
  · exact finish d.gcd (D.odd_base ha hb d.ab hc cp hx hy za zb zc ht te et ey)
  · exact ((Nat.not_even_iff_odd.mpr ((ha.mul hb).mul hc)) (even_iff_two_dvd.mpr ev)).elim

end MSW.Place
