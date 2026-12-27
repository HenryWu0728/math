module

public import MSW.ZPower

/-!
At an odd degree `m`, write the coordinates as Teichmüller representatives
times principal units. The parameter `T` records the displacement of the first
`m`-th power from its representative. The second displacement is `-T`.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} {x y u : R} {m n d : ℤ} {j t : ℕ}

theorem field_comm (a : k) (m : ℤ) (n : ℕ) : (a^m)^n=(a^n)^m := by
  rw [←zpow_natCast,←zpow_natCast a,←zpow_mul,mul_comm,zpow_mul]

theorem field_nmul (a : k) (n : ℕ) (m : ℤ) : a^((n:ℤ)*m)=(a^m)^n := by
  rw [mul_comm,zpow_mul,zpow_natCast]

omit [IsDomain R] in
theorem qmul (a : R) (j : ℕ) (m : ℤ) : a^((2:ℤ)^j*m)=(a^(2^j))^m := by
  simpa using zp_nat_mul a (2^j) m

omit [IsDomain R] in
theorem qmul' (a : R) (j : ℕ) (m : ℤ) : a^((2:ℤ)^j*m)=(a^m)^(2^j) := by
  rw [qmul,zp_comm]

omit [IsDomain R] in
theorem twice (a : R) (m : ℤ) : a^(2*m)=(a^m)^2 := by
  simpa using qmul' a 1 m

omit [IsDomain R] in
theorem four (a : R) (m : ℤ) : a^(4*m)=(a^m)^4 := by
  simpa using qmul' a 2 m

theorem principal (ru : D.rd u=1) : IsUnit u := (D.un _).mp (ru.trans_ne one_ne_zero)

theorem abs_one (hx : D.rd x ≠ 0) (e : x^m=1) : x^m.natAbs=1 := by
  have hu := (D.un _).mp hx
  rw [←zp_nat, Int.natCast_natAbs]
  rcases le_total (0:ℤ) m with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  have v := zp_add hu (-m) m
  rw [neg_add_cancel,e,mul_one,show x^(0:ℤ)=1 by simpa using zp_nat x 0] at v
  exact v.symm

theorem odd_ne (om : Odd m) : m ≠ 0 := by rw [Int.odd_iff] at om;omega

theorem rd_linear [CharP k 2] (ru : D.rd u=1) (om : Odd m) :
    ∃ z, u^m=1+(u-1)*z ∧ D.rd z=1 := by
  have hz : D.rd (u-1)=0 := by simp [ru]
  obtain ⟨a,e⟩ := D.zfirst hz m
  rw [add_sub_cancel] at e
  refine ⟨(m:R)+(u-1)*a,by linear_combination e,?_⟩
  obtain ⟨b,rfl⟩ := om
  simp [hz,map_ofNat,CharTwo.two_eq_zero]

theorem reduction (D : Place R k) (e : 1+x^m+y^m=0) : 1+D.rd x^m+D.rd y^m=0 := by
  simpa only [map_add,map_one,map_zero,D.rd_zp] using congrArg D.rd e

variable (D) [CharP k 2]
theorem cyclo_pair_at (hx : (D.rd x^m)^3 = 1) (hy : (D.rd y^m)^3 = 1) (z : 1+x^m+y^m = 0) :
    Pair D (D.lf (D.rd x)^m) (D.lf (D.rd y)^m) := by
  let a := D.rd x^m
  let b := D.rd y^m
  have e : 1+a+b=0 := reduction D z
  have ca : a^3 = 1 := hx
  have cb : b^3 = 1 := hy
  have na : a ≠ 0 := by intro h; rw [h] at ca; simp at ca
  have nb : b ≠ 0 := by intro h; rw [h] at cb; simp at cb
  have sa : a ≠ 1 := by intro h; apply nb; rw [h,CharTwo.add_self_eq_zero,zero_add] at e; exact e
  have sb : b ≠ 1 := by intro h; apply na; rw [h,add_right_comm,CharTwo.add_self_eq_zero,zero_add] at e; exact e
  have a2 : a^2=b := by
    have q : 1+a+a^2=0 := (mul_eq_zero.mp (show (a-1)*(1+a+a^2)=0 by linear_combination ca)).resolve_left
      (sub_ne_zero.mpr sa)
    linear_combination q-e
  have b2 : b^2=a := by
    have q : 1+b+b^2=0 := (mul_eq_zero.mp (show (b-1)*(1+b+b^2)=0 by linear_combination cb)).resolve_left
      (sub_ne_zero.mpr sb)
    linear_combination q-e
  have ab : a*b=1 := by rw [←a2,←pow_succ',ca]
  have sep : a ≠ b := by
    intro h
    rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero] at e
    exact one_ne_zero e
  rw [←D.lf_zp,←D.lf_zp]
  change Pair D (D.lf a) (D.lf b)
  refine ⟨?_, by rw [←map_pow,a2],by rw [←map_pow,b2],by rw [←map_mul,ab,map_one],
    by simpa,by simpa,by simpa⟩
  have h₃ : (D.lf a)^3=1 := by rw [←map_pow,ca,map_one]
  have ne : D.lf a ≠ 1 := by intro h; apply sa; rw [←D.rd_lf a,h,map_one]
  rw [←a2,map_pow D.lf a 2]
  exact (mul_eq_zero.mp (show (D.lf a-1)*(1+D.lf a+(D.lf a)^2)=0 by linear_combination h₃)).resolve_left
    (sub_ne_zero.mpr ne)

theorem cyclo_pair (hx : D.rd x^3 = 1) (hy : D.rd y^3 = 1) (z : 1+x^m+y^m = 0) :
    Pair D (D.lf (D.rd x)^m) (D.lf (D.rd y)^m) :=
  cyclo_pair_at D (by rw [field_comm,hx,one_zpow]) (by rw [field_comm,hy,one_zpow]) z

structure Base (x y : R) (m : ℤ) where
  u : R
  v : R
  A : R
  B : R
  T : R
  t : ℕ
  om : Odd m
  pair : Pair D A B
  ru : D.rd u = 1
  rv : D.rd v = 1
  ex : x = D.lf (D.rd x)*u
  ey : y = D.lf (D.rd y)*v
  a : D.lf (D.rd x)^m = A
  b : D.lf (D.rd y)^m = B
  tx : x^m = A+T
  ty : y^m = B-T
  xu : u^m = 1+B*T
  yv : v^m = 1-A*T
  tp : 0 < t
  et : D.Ex T t

theorem base_at (om : Odd m) (cx : (D.rd x^m)^3 = 1) (cy : (D.rd y^m)^3 = 1) (z : 1+x^m+y^m = 0)
    (nt : x^m-D.lf (D.rd x)^m ≠ 0) : Nonempty (Base D x y m) := by
  have mp : m ≠ 0 := by rw [Int.odd_iff] at om; omega
  have xx : D.rd x ≠ 0 := by intro h;apply nonzero cx;rw [h,zero_zpow _ mp]
  have yy : D.rd y ≠ 0 := by intro h;apply nonzero cy;rw [h,zero_zpow _ mp]
  obtain ⟨z₁,u₁,x₁⟩ := parameter D xx
  obtain ⟨z₂,u₂,x₂⟩ := parameter D yy
  let A := D.lf (D.rd x)^m
  let B := D.lf (D.rd y)^m
  let T := x^m-A
  have ra : Pair D A B := cyclo_pair_at D cx cy z
  have tx : x^m = A+T := by unfold T; ring
  have ty : y^m = B-T := by linear_combination z-tx-ra.sum
  have ep : T ≠ 0 := nt
  obtain ⟨t,et⟩ := D.at_some ep
  have tp : 0<t := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at et
    obtain ⟨w,rw,ew⟩ := et
    have rt : D.rd T = 0 := by simp [T,A,D.rd_zp]
    rw [ew,pow_zero,one_mul] at rt
    exact rw rt
  refine ⟨⟨1+z₁,1+z₂,A,B,T,t,om,ra,by simp [u₁],by simp [u₂],x₁,x₂,
    rfl,rfl,tx,ty,?_,?_,tp,et⟩⟩
  · apply mul_left_cancel₀ ((D.un _).mp ra.na).ne_zero
    rw [show A*(1+z₁)^m = x^m from by rw [x₁,zp_mul]]
    linear_combination tx - T*ra.prod
  · apply mul_left_cancel₀ ((D.un _).mp ra.nb).ne_zero
    rw [show B*(1+z₂)^m = y^m from by rw [x₂,zp_mul]]
    linear_combination ty + T*ra.prod

theorem base (om : Odd m) (cx : D.rd x^3 = 1) (cy : D.rd y^3 = 1) (z : 1+x^m+y^m = 0)
    (nt : ∀ n : ℕ, 0 < n → x^n=1 → y^n=1 → False) : Nonempty (Base D x y m) := by
  apply base_at D om (by rw [field_comm,cx,one_zpow]) (by rw [field_comm,cy,one_zpow]) z
  intro h
  have tx := sub_eq_zero.mp h
  have ra := cyclo_pair D cx cy z
  have ty : y^m = D.lf (D.rd y)^m := by linear_combination z-tx-ra.sum
  have non := mul_ne_zero (odd_ne om) (by decide : (3:ℤ)≠0)
  apply nt (m*3).natAbs (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr non))
  · apply abs_one (D:=D) (nonzero cx)
    rw [show x^(m*3)=(x^m)^3 by simpa using zp_mul_nat x m 3,tx,pow_succ,ra.sq,mul_comm,ra.prod]
  · apply abs_one (D:=D) (nonzero cy)
    rw [show y^(m*3)=(y^m)^3 by simpa using zp_mul_nat y m 3,ty,pow_succ,ra.sq',ra.prod]

theorem pow_close (D : Place R k) {u : R} (ru : D.rd u = 1)
    (om : Odd m) (hn : D.Lo (u^m-1) t) :
    D.Lo (u-1) t ∧ D.Lo (u^m-1-(u-1)) (min (D.e+t) (2*t)) := by
  obtain ⟨a,ha⟩ := D.zfirst (show D.rd (u-1)=0 by simp [ru]) m
  rw [add_sub_cancel] at ha
  have r : D.rd (u-1) = 0 := by simp [ru]
  have un := (D.un _).mp (show D.rd ((m:R)+(u-1)*a) ≠ 0 by simp [r, zodd_cast_one om])
  have h : D.Lo (u-1) t := by
    change D.π^t ∣ u-1
    apply un.dvd_mul_right.mp
    exact hn.as_eq (by linear_combination ha)
  refine ⟨h,?_⟩
  obtain ⟨b,hb⟩ := om
  have mb : (m:R)=2*b+1 := by rw [hb];simp
  exact (((D.at_two.lo.right (b:R)).mul h).combine ((h.pow 2).right a)
    (by rw [mb] at ha; linear_combination -ha) (by omega) (by omega))

theorem principal_pow (D : Place R k) {u : R} (ru : D.rd u = 1) (om : Odd m)
    (hn : D.Lo (u^m-1) t) (od : Odd d) :
    D.Lo (u^d-1-(u^m-1)) (min (D.e+t) (2*t)) := by
  obtain ⟨h,hm⟩ := pow_close D ru om hn
  obtain ⟨a,ha⟩ := D.zfirst (show D.rd (u-1)=0 by simp [ru]) d
  rw [add_sub_cancel] at ha
  obtain ⟨b,hb⟩ := od
  have mb : (d:R)=2*b+1 := by rw [hb];simp
  have hj : D.Lo (u^d-1-(u-1)) (min (D.e+t) (2*t)) :=
    (((D.at_two.lo.right (b:R)).mul h).combine ((h.pow 2).right a)
      (by rw [mb] at ha; linear_combination -ha) (by omega) (by omega))
  exact hj.sclose hm.reverse le_rfl le_rfl

end MSW.Place.ZCyclo
