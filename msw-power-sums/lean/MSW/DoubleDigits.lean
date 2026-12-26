module

public import MSW.DoubleLift

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T Z : R} {m d t i h : ℕ}

omit [CharP k 2] [PerfectRing k 2] in
lemma pull {x y : R} (he : t ≤ D.e) (z : D.Layer D.e)
    (hx : D.Lo x t) (hy : D.tr D.e y = D.tr D.e x*z) : D.Lo y t := by
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hh : D.tr D.e y = D.tr D.e (x*w) := by rw [map_mul]; exact hy
  simpa using ((D.same.mp hh).down he).add (hx.right w)

omit [CharP k 2] [PerfectRing k 2] in
lemma coeff {u : k} (hu : u ≠ 0) (ht : 0 < t) (_he : t ≤ D.e)
    (hz : ∃ v : k, D.Lo (Z * D.lf u-D.lf v) t) :
    D.Lo (Z-D.lf (D.rd Z)) t := by
  obtain ⟨v,hv⟩ := hz
  have hh : D.rd Z * u = v := by simpa using sub_eq_zero.mp (by
    rw [← map_sub]; exact hv.red ht : D.rd (Z*D.lf u)-D.rd (D.lf v)=0)
  rw [← hh,map_mul,← sub_mul] at hv
  exact ((D.un _).mp (by simpa using hu : D.rd (D.lf u) ≠ 0)).dvd_mul_right.mp hv

lemma baseDigit (et : D.Ex T t) (hp : 0<t) (he : t*2^i ≤ D.e)
    (hx : D.Lo (x-D.lf (D.rd x)) t) (hy : D.Lo (y-D.lf (D.rd y)) t)
    {u : k} (hu : u≠0) (hz : ∃ b, D.tr D.e Z * D.C u =
      D.tr D.e (E x y d)^(2^i) + D.tr D.e T^(2^(i+1))*b) :
    D.Lo (Z-D.lf (D.rd Z)) (t*2^i) := by
  have ht : t ≤ D.e := (Nat.le_mul_of_pos_right _ (by positivity)).trans he
  have e : D.Lo (E x y d-D.lf (D.rd (E x y d))) t := by
    apply D.same.mp
    rw [D.to_co ht]
    simp only [E,map_add,map_mul,map_pow,hx.eq,hy.eq,D.to_co ht]
  have h₁ : D.Lo ((E x y d)^(2^i)-D.lf (D.rd (E x y d)^(2^i))) (t*2^i) := by
    apply D.same.mp
    have : CharP (D.Layer (t*2^i)) 2 := D.second_char (by positivity) he
    have hv := (e.pow (2^i)).vanish
    rw [map_pow,map_sub,sub_pow_expChar_pow] at hv
    rw [map_pow,map_pow D.lf,map_pow]
    exact sub_eq_zero.mp hv
  obtain ⟨b,hb⟩ := hz
  have h₂ : D.Lo (Z*D.lf u-(E x y d)^(2^i)) (t*2^i) := by
    apply pull D he (D.tr D.e T^(2^i)*b) (et.lo.pow _)
    rw [map_sub,map_mul,D.to_co le_rfl,map_pow,map_pow]
    change D.tr D.e Z*D.C u - _ = _
    rw [hb,pow_succ,pow_mul]
    ring
  apply coeff D hu (by positivity) he
  exact ⟨D.rd (E x y d)^(2^i),by simpa using h₂.add h₁⟩

lemma nextDigit (et : D.Ex T t) (he : t*2^(i+1) ≤ D.e)
    {u v : k}
    (hz : ∃ b, D.tr D.e Z * D.C u =
      D.tr D.e (E x y d)^(2^i) + D.tr D.e T^(2^(i+1))*b)
    (hv : ∃ b, D.tr D.e (E x y d) = D.C v + D.tr D.e T + D.tr D.e T^2*b) :
    D.Lo (Z*D.lf u - (D.lf (v^(2^i))+T^(2^i))) (t*2^(i+1)) := by
  obtain ⟨b,hb⟩ := hz
  obtain ⟨w,hw⟩ := hv
  apply pull D he (w^(2^i)+b) (et.lo.pow _)
  rw [map_sub,map_mul,map_add,map_pow (D.tr D.e),map_pow (D.tr D.e),D.to_co le_rfl,D.to_co le_rfl]
  change D.tr D.e Z*D.C u - (D.C (v^(2^i))+_) = _
  rw [hb,hw,add_pow_expChar_pow,add_pow_expChar_pow,mul_pow,map_pow D.C,
    ← pow_mul,← pow_succ']
  ring

omit [CharP k 2] [PerfectRing k 2] in
lemma exactDigit (et : D.Ex T t) (hp : 0<t) {u v : k} (hu : u≠0)
    (hn : D.Lo (Z*D.lf u - (D.lf v+T^(2^i))) (t*2^(i+1))) :
    D.Ex (Z-D.lf (D.rd Z)) (t*2^i) := by
  have hh : D.Ex (Z*D.lf u-D.lf v) (t*2^i) := by
    apply (et.pow (2^i)).transfer (m:=t*2^(i+1))
    · rwa [sub_sub]
    · rw [pow_succ,← mul_assoc]
      have : 0 < t*2^i := by positivity
      omega
  have hv : D.rd Z*u=v := by
    have he := hh.lo.red (by positivity)
    simpa [sub_eq_zero] using he
  rw [← hv,map_mul,← sub_mul] at hh
  apply D.exact_of (((D.un _).mp (by simpa using hu : D.rd (D.lf u) ≠ 0)).dvd_mul_right.mp hh.lo)
  intro h
  exact Nat.not_succ_le_self _ (hh.le (h.right _))



omit [CharP k 2] [PerfectRing k 2] in
lemma lowPower {a b : R} (ht : 0<t) (he : t*2^i ≤ D.e) (ha : D.Lo (a-b) t) :
    D.Lo (a^(2^i)-b^(2^i)) (t*2^i) := by
  have : CharP (D.Layer (t*2^i)) 2 := D.second_char (by positivity) he
  apply D.same.mp
  rw [map_pow,map_pow,← sub_eq_zero,← sub_pow_expChar_pow,← map_sub,← map_pow]
  exact (ha.pow _).vanish

omit [PerfectRing k 2] in
lemma baseTransfer (hm : Odd m) (hx : D.rd x ≠ 0) (ht : 0<t)
    (et : D.Ex (x-D.lf (D.rd x)) t) (hh : 0<h) (he : t*(2^(i+1)*h)=D.e)
    (hz : (x^m-D.lf (D.rd x^m))^(2^(i+1)*h)=2*Z)
    (zs : D.Lo (Z-D.lf (D.rd Z)) (t*2^i)) :
    ∃ W, (x-D.lf (D.rd x))^(2^(i+1)*h)=2*W ∧ D.Lo (W-D.lf (D.rd W)) (t*2^i) := by
  have te : t*2^i ≤ D.e := by
    rw [← he]
    apply Nat.mul_le_mul_left
    rw [pow_succ]
    have := Nat.le_mul_of_pos_right (2^i*2) hh
    omega
  obtain ⟨b,hb,hr,hl⟩ := exactOdd D hm hx ht et ((Nat.le_mul_of_pos_right _ (by positivity)).trans te)
  obtain ⟨W,hw⟩ := D.at_two.dvd ((et.pow (2^(i+1)*h)).lo.down he.ge)
  have eq : Z=W*b^(2^(i+1)*h) := by
    apply mul_left_cancel₀ D.at_two.ne
    rw [← mul_assoc,← hw,← mul_pow,← hb,hz]
  refine ⟨W,hw,?_⟩
  have hu : D.rd b ^ (2^(i+1)*h) ≠ 0 := by rw [hr];exact pow_ne_zero _ (pow_ne_zero _ hx)
  apply coeff D hu (by positivity) te
  refine ⟨D.rd Z,?_⟩
  apply D.same.mp
  rw [← zs.eq,eq,map_mul,map_mul]
  rw [← hr] at hl
  rw [pow_succ,mul_assoc (2^i),map_pow D.lf, pow_mul b, pow_mul (D.lf _),
    map_pow (D.tr _) _ (2*h), map_pow (D.tr _) _ (2*h), (lowPower D ht te hl).eq]

end MSW.Place.Double
