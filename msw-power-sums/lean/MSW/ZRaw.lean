module
public import MSW.ZPower

@[expose] public section
noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]
variable {x y T A B P Q u v : R} {m n : ℤ}

include D in
theorem normalize (u : R) (n : ℤ) :
    ∃ w : R, (1+2*u)^n = 1+2*n*(u+u^2*((n:R)-1+2*w)) := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [zp_nat,Int.cast_natCast]; exact Cyclo.normalize D u n
  obtain ⟨w,h⟩ := Cyclo.normalize D u n
  have un : IsUnit (1+2*u) := (D.un _).mp (by simp [map_ofNat,CharTwo.two_eq_zero])
  have e : (1+2*u)^(-(n:ℤ)) * (1+2*u)^n = 1 := by
    rw [← zp_nat,← zp_add un,neg_add_cancel,show (0:ℤ)=↑(0:ℕ) by rfl,zp_nat,pow_zero]
  let c := (n:R)-1+2*w
  obtain ⟨r,er⟩ := (un.pow n).dvd (a:=w-n*u*c+n*u*(1+u*c)*(n+1))
  refine ⟨r,?_⟩
  apply mul_right_cancel₀ (un.pow n).ne_zero
  rw [e]
  push_cast
  unfold c at er
  linear_combination -(1-2*n*(u+u^2*(-(n:R)-1)))*h-4*n*u^2*er

def digit (R : Type*) [CommRing R] (n : ℤ) : R := if n%2=1 then 0 else 1

omit [IsDomain R] in
theorem digit_mod (n : ℤ) (w : R) :
    ∃ z : R, (n:R)-1+2*w = digit R n + 2*z := by
  unfold digit
  split
  · rename_i h
    obtain ⟨b,hb⟩ := Int.odd_iff.mpr h
    exact ⟨b+w,by rw [hb,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one];ring⟩
  · rename_i h
    obtain ⟨b,hb⟩ : 2 ∣ n := by omega
    exact ⟨b-1+w,by rw [hb,Int.cast_mul,Int.cast_ofNat];ring⟩

variable {D} [CharZero R]
theorem raw (ab : Pair D A B) (np : n≠0)
    (e : 1+A*(1+2*u)^n+B*(1+2*v)^n=0) :
    ∃ C F : R, D.rd C=D.rd (digit R n) ∧ D.rd F=D.rd (digit R n) ∧
      A*(u+u^2*C)+B*(v+v^2*F)=0 := by
  obtain ⟨r,er⟩ := normalize D u n
  obtain ⟨s,es⟩ := normalize D v n
  obtain ⟨a,ea⟩ := digit_mod n r
  obtain ⟨b,eb⟩ := digit_mod n s
  rw [er,es,ea,eb] at e
  refine ⟨digit R n+2*a,digit R n+2*b,by simp [map_ofNat,CharTwo.two_eq_zero],
    by simp [map_ofNat,CharTwo.two_eq_zero],?_⟩
  apply mul_left_cancel₀ (mul_ne_zero D.at_two.ne (Int.cast_ne_zero.mpr np))
  linear_combination e-ab.sum


theorem doubleShift {m n : ℕ} (na : D.rd A ≠ 0) (nb : D.rd B ≠ 0) (sm : 1+A+B=0) (ru : D.rd u=0) (rv : D.rd v=0)
    (mp : 0<m) (mn : m<n)
    (e : 1+A*(1+2*u)^m+B*(1+2*v)^m=0)
    (e' : 1+A*(1+2*u)^n+B*(1+2*v)^n=0) :
    ∃ j : ℕ, 0<j ∧ (1+2*u)^j=1 ∧ (1+2*v)^j=1 := by
  have gp := Nat.gcd_pos_of_pos_left n mp
  let g := m.gcd n
  obtain ⟨h,eh⟩ := Nat.gcd_dvd_left m n
  obtain ⟨i,ei⟩ := Nat.gcd_dvd_right m n
  have hp : 0 < h := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at eh;omega)
  have hi : h < i := lt_of_mul_lt_mul_left (by unfold g;omega : g*h < g*i) (Nat.zero_le _)
  have ho : Odd h ∨ Odd i := by
    by_contra! neg
    have dg : g*2 ∣ g := Nat.dvd_gcd
      (by rw [eh];exact mul_dvd_mul_left _ (even_iff_two_dvd.mp neg.1))
      (by rw [ei];exact mul_dvd_mul_left _ (even_iff_two_dvd.mp neg.2))
    have := Nat.le_of_dvd gp dg
    unfold g at *
    omega
  obtain ⟨r,er⟩ := mulPowErr u g
  obtain ⟨s,es⟩ := mulPowErr v g
  rw [eh,pow_mul,pow_mul,er,es, mul_assoc 2 u,mul_assoc 2 v] at e
  rw [ei,pow_mul,pow_mul,er,es, mul_assoc 2 u,mul_assoc 2 v] at e'
  obtain ⟨a,b⟩ := Below.curvature D (by simp [ru]) (by simp [rv]) na nb sm hp hi ho e e'
  rw [mul_assoc,a,mul_zero,add_zero] at er
  rw [mul_assoc,b,mul_zero,add_zero] at es
  exact ⟨g,gp,er,es⟩


theorem double_high (ab : Pair D A B) (ru : D.rd u=0) (rv : D.rd v=0)
    (mp : m≠0) (np : n≠0) (mn : m≠n)
    (e : 1+A*(1+2*u)^m+B*(1+2*v)^m=0)
    (e' : 1+A*(1+2*u)^n+B*(1+2*v)^n=0) :
    ∃ j : ℕ, 0<j ∧ (1+2*u)^j=1 ∧ (1+2*v)^j=1 := by
  let T (i : ℤ) := 1+A*(1+2*u)^i+B*(1+2*v)^i=0
  have eq : T 0 := by
    change 1+A*(1+2*u)^((0:ℕ):ℤ)+B*(1+2*v)^((0:ℕ):ℤ)=0
    simpa only [zp_nat,pow_zero,mul_one] using ab.sum
  obtain ⟨a,b,c,h,g,t,p,q⟩ : ∃ a b c : ℤ, a<b ∧ b<c ∧ T a ∧ T b ∧ T c := by
    rcases lt_or_gt_of_ne mn with l|l <;> rcases lt_or_gt_of_ne mp with r|r <;>
      rcases lt_or_gt_of_ne np with s|s
    · exact ⟨_,_,_,l,s,e,e',eq⟩
    · exact ⟨_,_,_,r,s,e,eq,e'⟩
    · omega
    · exact ⟨_,_,_,r,l,eq,e,e'⟩
    · exact ⟨_,_,_,l,r,e',e,eq⟩
    · omega
    · exact ⟨_,_,_,s,r,e',eq,e⟩
    · exact ⟨_,_,_,s,l,eq,e',e⟩
  have um (w : R) : IsUnit (1+2*w) := (D.un _).mp (by simp [map_ofNat,CharTwo.two_eq_zero])
  have nz (w : R) : D.rd ((1+2*w)^a) ≠ 0 := by
    rw [D.rd_zp]; simp [map_ofNat,CharTwo.two_eq_zero]
  have inc (b : ℤ) (h : a<b) (r : T b) :
      1+A*(1+2*u)^a*(1+2*u)^(b-a).toNat+B*(1+2*v)^a*(1+2*v)^(b-a).toNat=0 := by
    rw [mul_assoc,mul_assoc B,←zp_nat,←zp_nat _ (b-a).toNat,←zp_add (um _),←zp_add (um _),
      Int.toNat_of_nonneg (by omega),add_sub_cancel]
    exact r
  exact doubleShift (by rw [map_mul];exact mul_ne_zero ab.na (nz u))
    (by rw [map_mul];exact mul_ne_zero ab.nb (nz v)) t ru rv (by omega) (by omega)
    (inc b h p) (inc c (h.trans g) q)

theorem double_high_any (ab : Pair D A B) (pq : Pair D P Q)
    (ru : D.rd u=0) (rv : D.rd v=0) (mp : m≠0) (np : n≠0) (mn : m≠n)
    (e : 1+A*(1+2*u)^m+B*(1+2*v)^m=0)
    (e' : 1+P*(1+2*u)^n+Q*(1+2*v)^n=0) :
    ∃ j : ℕ, 0<j ∧ (1+2*u)^j=1 ∧ (1+2*v)^j=1 := by
  rcases ab.compare pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact double_high ab ru rv mp np mn e e'
  obtain ⟨C,F,_,_,r⟩ := raw ab mp e
  obtain ⟨G,H,_,_,s⟩ := raw pq np e'
  let a := Q*(1+u*C)
  let b := P*(1+v*F)
  let c := P*(1+u*G)
  let d := Q*(1+v*H)
  have un : a*d-b*c ≠ 0 := by
    apply IsUnit.ne_zero
    apply (D.un _).mp
    unfold a b c d
    simp only [map_sub,map_add,map_mul,map_one,ru,rv,zero_mul,add_zero,mul_one,
      ←sq,←map_pow, ab.sq,ab.sq']
    exact sub_ne_zero.mpr ab.sep.symm
  have uz : u=0 := by
    apply mul_left_cancel₀ un
    unfold a b c d
    linear_combination Q*(1+v*H)*r - P*(1+v*F)*s
  have vz : v=0 := by
    apply mul_left_cancel₀ un
    unfold a b c d
    linear_combination Q*(1+u*C)*s - P*(1+u*G)*r
  exact ⟨1,by decide,by simp [uz],by simp [vz]⟩

end MSW.Place.ZCyclo

