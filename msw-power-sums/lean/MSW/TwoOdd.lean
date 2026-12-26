module

public import MSW.WindowLevel

@[expose] public section
noncomputable section
namespace MSW.Place.Window
open Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {x y T Z : R} {m e h i t d n : ℕ}

theorem noncyclo (hm : Odd m) (he : Odd e) (me : m < e) (hd : Odd d)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (ze : S x y e=0) (zn : S x y (2^(i+1)*d)=0)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0)
    (ht : 0<t) (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t) : False := by
  obtain ⟨h,Z,H⟩ := Double.contact D hm hd x y hx hy zm zn nc ht et ey
  have ev : Even (2^(i+1)*h) :=
    even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have g := digit D hm he me hx hy zm ze et ey ht H.depth ev H.eq
  have le := g.exact.le H.low
  have p : 2^i ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using le : t*2^i ≤ t*1) ht
  have iz : i=0 := by
    by_contra ne
    have := Below.succPow (Nat.pos_of_ne_zero ne)
    omega
  subst i
  by_cases hh : 1<h
  · obtain ⟨j,hj⟩ := g.order
    have eq : h=2^j := by norm_num at hj; omega
    have jn : j≠0 := by intro z; simp [z] at eq; omega
    have eh : Even h := even_iff_two_dvd.mpr (eq ▸ dvd_pow_self _ jn)
    exact compare_high D g (D.odd_sum zm) (pow_ne_zero _ hx) (pow_ne_zero _ hy) ev (H.small rfl hh eh)
  have := H.pos
  obtain rfl : h=1 := by omega
  have eq := H.eq
  rw [mul_one] at eq
  obtain ⟨L,M,lv⟩ := Double.level D hm hx hy zm eq
  have te : 2*t=D.e := by simpa [Nat.mul_comm] using H.depth
  obtain ⟨s,r,_,eg,gs,rx,_⟩ := gap D hm he me hx hy zm ze (by omega) et ey
  have xe : D.rd x^e=D.rd x^m := by rw [eg,pow_add,rx,mul_one]
  have sp : 2≤s := by
    by_contra! he
    have := Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0<2) (show s ≤ 1 by omega))
    norm_num at this
    omega
  have gp : 4 ∣ e-m := by
    rw [eg,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 sp) _
  have z := lv.eval D zn
  obtain ⟨rx',dc⟩ := small_level D hx hy zm g lv (D.odd_sum zn)
    (D.odd_digit_eq (D.odd_sum zn) hd z) (Double.line D (D.odd_sum zn) hd z)
  exact D.odd_eight hm he hd me x y hx hy zm ze zn xe rx' gp ht g.size te dc

theorem high (hm : Odd m) (he : Odd e) (me : m < e)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : S x y m=0) (ze : S x y e=0)
    (zn : S x y (2^(i+1)*n)=0) (np : 0<n)
    (cc : 1+D.rd x^(2^(i+1)*n)*D.rd y^(2^(i+1)*n)=0)
    (ht : 0<t) (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (lo : t*2^i<D.e) (hi : D.e≤t*2^(i+1)) : 1+D.rd x^m*D.rd y^m=0 := by
  have ex := D.odd_ex hm hx et
  obtain ⟨Z,hz⟩ := D.at_two.dvd ((ex.pow _).lo.down hi)
  obtain ⟨L,M,lv⟩ := Double.level D hm hx hy zm hz
  rcases hi.eq_or_lt with eq|lt
  · have ev : Even (2^(i+1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have dg := digit D hm he me hx hy zm ze et ey ht eq.symm ev hz
    by_cases iz : i=0
    · subst i
      exact (small_high D hx hy zm dg lv np zn cc).elim
    have ti := Nat.mul_lt_mul_of_pos_left (show 1<2^i from Below.succPow (by omega)) ht
    rw [mul_one] at ti
    exact lv.highRow D hx hy (D.odd_sum zm) ex ti lo dg.exact ht zn np cc
  · have l : 0<t*2^(i+1)-D.e := by omega
    have hl : t*2^(i+1)-D.e < t*2^i := by
      have : 0 < t*2^i := by positivity
      rw [pow_succ,←mul_assoc]; omega
    have ez := (ex.pow _).div D.at_two hz
    exact lv.highRow D hx hy (D.odd_sum zm) ex hl lo
      (by simpa [delta,ez.lo.red l] using ez) l zn np cc


omit [CharZero R] in
theorem low_cyclo (hm : Odd m) (hd : Odd d) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (zm : S x y m=0) (zn : S x y (2^(i+1)*d)=0)
    (cc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)=0)
    (ht : 0<t) (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (le : t*2^(i+1)≤D.e) : 1+D.rd x^m*D.rd y^m=0 := by
  rcases le.lt_or_eq with lt|eq
  · obtain ⟨a,b⟩ := Double.lowPair D hm hd hx hy zm zn ht et ey lt
    have e := Double.cycloUp (show D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)=1 by grind)
    rw [a,b] at e
    rw [e,CharTwo.add_self_eq_zero]
  have ex := D.odd_ex hm hx et
  obtain ⟨Z,hz⟩ := D.at_two.dvd ((ex.pow _).lo.down eq.ge)
  obtain ⟨L,M,lv⟩ := Double.level D hm hx hy zm hz
  have uz : D.rd Z ≠ 0 := by
    have ez := (ex.pow _).div D.at_two hz
    rw [eq,Nat.sub_self] at ez
    obtain ⟨w,hw,ew⟩ := ez
    simpa [ew]
  have h := D.odd_digit_eq (D.odd_sum zn) hd (lv.eval D zn)
  rw [cc] at h
  have ln := eq_zero_of_pow_eq_zero h
  have s := frob_one (D.odd_sum zm) (i+1)
  have l : (D.rd x^m)^(2^(i+1))*D.rd L+(D.rd y^m)^(2^(i+1))*D.rd M=0 := by
    rw [mul_comm,mul_comm _ (D.rd M),lv.left0,lv.right0,CharTwo.add_self_eq_zero]
  have r := D.odd_sum zn
  have ne : D.rd L≠0 := fun e ↦ uz (by rw [← lv.left0,e,zero_mul])
  have same := Below.unique (r:=D.rd M/D.rd L)
    (show 1+(D.rd x^m)^(2^(i+1))+(D.rd y^m)^(2^(i+1))=0 by grind)
    (show 1+D.rd x^(2^(i+1)*d)+D.rd y^(2^(i+1)*d)=0 by grind)
    (by field_simp; linear_combination l) (by field_simp; linear_combination ln)
  rw [←same.1,←same.2,←mul_pow,←one_pow (M:=k) (2^(i+1)),←add_pow_expChar_pow] at cc
  exact eq_zero_of_pow_eq_zero cc

end MSW.Place.Window
