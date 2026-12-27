module

public import MSW.ZWindowEq

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZWindow
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {x y T Z : R} {m e : ℤ} {h i p q t : ℕ}

theorem first_order (hm : Odd m) (he : Odd e) (me : m < e) (hx : D.rd x ≠ 0)
    (hy : D.rd y ≠ 0) (zm : ZS x y m=0) (ze : ZS x y e=0)
    (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (ht : 0<t) (th : t*h=D.e) (hp : p=2^i) (hq : q=p*2) (ph : p<h) (qh : h<q)
    (shape : Even h ∨ (D.rd x^m)^p=D.rd x^m) : False := by
  let A := D.rd x^m
  let B := D.rd y^m
  let T := x^m-D.lf A
  let a := q-h
  have ap : a<p := by unfold a; omega
  have ha : 0<a := by unfold a; omega
  have ta : t*p < D.e := th ▸ Nat.mul_lt_mul_of_pos_left ph ht
  have ex : D.Ex T t := D.zodd_ex hm hx et
  obtain ⟨Z,hz⟩ := D.at_two.dvd ((ex.pow h).lo.down th.ge)
  have uz : D.rd Z ≠ 0 := by
    have ez := (ex.pow h).div D.at_two hz
    rw [th,Nat.sub_self] at ez
    obtain ⟨w,hw,ew⟩ := ez
    simpa [ew]
  have eq : T^q = 2*(Z*T^a) := by
    rw [← mul_assoc,← hz,← pow_add,show h+a=q by unfold a; omega]
  obtain ⟨c,_,ec⟩ := odd_eq D hm he me hx hy zm ze et ey hp hq ta eq rfl
  obtain ⟨c₀,rfl⟩ := Ideal.Quotient.mk_surjective c
  let U := D.lf (A*B)
  let W (n : ℕ) := D.lf (A^n+A)
  let G := U^q*Z*(W q+T)+T^(p-a)*U^(q+p)*(W p+T)+c₀*Z^2*T^a*(W (q*2)+T)
  have lg : D.Lo G (2*t) := by
    apply (ex.pow a).cancel
    have le : t*a+2*t ≤ D.e := by
      rw [← th,mul_comm 2 t,← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    apply Lo.down _ le
    apply D.vanish.mp
    change (D.C A*D.C B)^q*(D.tr D.e (Z*T^a)*((D.C A)^q+D.C A+D.tr D.e T)
      +D.tr D.e T^p*(D.C A*D.C B)^p*(D.C A^p+D.C A+D.tr D.e T))+
       D.tr D.e c₀*D.tr D.e (Z*T^a)^2*((D.C A^q)^2+D.C A+D.tr D.e T)=0 at ec
    unfold G U W
    simp only [map_mul,map_add,map_pow,D.to_co le_rfl]
    rw [show D.tr D.e T^p = D.tr D.e T^a*D.tr D.e T^(p-a) by
      rw [← pow_add,Nat.add_sub_of_le ap.le]] at ec
    simp only [Place.C, map_mul,map_pow,pow_add,pow_mul] at ec ⊢
    linear_combination ec
  have nu : D.rd U ≠ 0 := by
    rw [show U = D.lf (A*B) by rfl,D.rd_lf]
    exact mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy)
  have rt : D.rd T=0 := ex.lo.red ht
  have aw : A^q=A := by
    have r := lg.red (by omega)
    simp only [G,map_add,map_mul,map_pow,rt,add_zero,zero_pow ha.ne',
      zero_pow (Nat.sub_pos_of_lt ap).ne',zero_mul,mul_zero] at r
    have l := (mul_eq_zero.mp r).resolve_left (mul_ne_zero (pow_ne_zero _ nu) uz)
    rw [show W q = D.lf (A^q+A) by rfl,D.rd_lf] at l
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg,CharTwo.neg_eq]; exact l)
  have ev : Even h := by
    rcases shape with e|e
    · exact e
    change A^p=A at e
    rw [hq,pow_mul,e,pow_two] at aw
    have ax := mul_left_cancel₀ (show A≠0 from zpow_ne_zero m hx) (aw.trans (mul_one A).symm)
    have ab : A+B=1 := D.zsum zm
    rw [ax] at ab
    exact (zpow_ne_zero m hy (show B=0 by linear_combination ab)).elim
  have ep : 2 ∣ p := by
    rw [hp]
    apply dvd_pow_self
    intro ei
    rw [ei,pow_zero] at hp
    omega
  have evh := even_iff_two_dvd.mp ev
  have a2 : 2≤a := by unfold a; omega
  have pa : 2≤p-a := by omega
  have hi := ((ex.pow (p-a)).lo.right (U^(q+p))).right (W p+T)
  have hj := ((ex.pow a).lo.left (c₀*Z^2)).right (W (q*2)+T)
  have hi' := hi.down (show 2*t≤t*(p-a) by rw [mul_comm]; exact Nat.mul_le_mul_left _ pa)
  have hj' := hj.down (show 2*t≤t*a by rw [mul_comm]; exact Nat.mul_le_mul_left _ a2)
  have h' : D.Lo (U^q*Z*T) (2*t) := by
    have ww : W q=0 := by simp [W,aw,CharTwo.add_self_eq_zero]
    unfold G at lg
    rw [ww,zero_add] at lg
    exact ((lg.sub hj').sub hi').as_eq (by ring)
  have hn := (ex.scale (show D.rd (U^q*Z) ≠ 0 by
    rw [map_mul,map_pow]; exact mul_ne_zero (pow_ne_zero _ nu) uz)).le h'
  omega

end MSW.Place.ZWindow
