module

public import MSW.ZCycloOrbit
public import MSW.ZCycloCases

/-!
Cyclotomic local uniqueness for the signed triple `(-a,b,c)`.

First separate the two parity patterns. The lemmas `odd_edge` and `even_edge` produce
the same leading congruence for every point, after raising the coordinates by a
common power of two in the second case. The orbit argument then identifies the
values for any two points. Only the last theorem specializes the degrees to `(-a,b,c)`.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {a b c m n d j i h : ℤ} {x y X Y : R}
variable {F : Type*} [Field F]

theorem even_data (np : n ≠ 0) (en : ¬Odd n) :
    ∃ (i : ℕ) (d : ℤ), 0 < i ∧ Odd d ∧ n=2^i*d := by
  obtain ⟨i,d,nd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr np) 2 (by decide)
  rw [Int.odd_iff] at en
  have ip : 0 < i := by
    by_contra! le
    rw [show i=0 by omega,pow_zero,one_mul] at e
    omega
  have v : (n.natAbs:ℤ) = 2^i*(d:ℤ) := by exact_mod_cast e
  rcases Int.natAbs_eq n with a|a
  · exact ⟨i,d,ip,Int.odd_iff.mpr (by omega),a.trans v⟩
  · exact ⟨i,-(d:ℤ),ip,Int.odd_iff.mpr (by omega),by rw [mul_neg,←v];omega⟩

theorem order_even (np : n≠0) (en : ¬Odd n) (dp : d≠0) (ed : ¬Odd d) :
    ∃ (j i : ℕ) (r l : ℤ), 0 < j ∧ j ≤ i ∧ Odd r ∧ Odd l ∧
      ((n=2^j*r ∧ d=2^i*l) ∨ (d=2^j*r ∧ n=2^i*l)) := by
  obtain ⟨j,r,jp,or',er⟩ := even_data np en
  obtain ⟨i,l,ip,ol,el⟩ := even_data dp ed
  rcases le_total j i with h|h
  · exact ⟨j,i,r,l,jp,h,or',ol,.inl ⟨er,el⟩⟩
  · exact ⟨i,j,l,r,ip,h,ol,or',.inr ⟨el,er⟩⟩

variable {D : Place R k} [CharP k 2] [PerfectRing k 2] [CharZero R]

theorem first_case (f : R →+* F) (hf : Function.Injective f)
    (p : Pt D a b c x y) (q : Pt D a b c X Y)
    (om : Odd m) (on' : Odd n) (mn : m<n) (dp : d≠0) (ed : ¬Odd d)
    (zm : ∀ x y, Pt D a b c x y → ZS x y m=0)
    (zn : ∀ x y, Pt D a b c x y → ZS x y n=0)
    (zd : ∀ x y, Pt D a b c x y → ZS x y d=0) (k : ℕ) :
    values k (f x) (f y)=values k (f X) (f Y) := by
  obtain ⟨j,l,jp,ol,rfl⟩ := even_data dp ed
  apply orbit D f hf (m:=m) (n:=n) (l:=1) om (by decide : 0<1) zm _ p q k
  intro u v r
  obtain ⟨b⟩ := base D om r.cx r.cy (zm u v r) r.nt
  exact ⟨b.t,by rw [pow_one,pow_one];exact odd_edge b r.cx r.cy on' mn (zn u v r) jp ol (zd u v r)⟩

theorem second_case (f : R →+* F) (hf : Function.Injective f)
    (p : Pt D a b c x y) (q : Pt D a b c X Y)
    (om : Odd m) (np : n≠0) (en : ¬Odd n) (dp : d≠0) (ed : ¬Odd d) (nd : n≠d)
    (zm : ∀ x y, Pt D a b c x y → ZS x y m=0)
    (zn : ∀ x y, Pt D a b c x y → ZS x y n=0)
    (zd : ∀ x y, Pt D a b c x y → ZS x y d=0) (k : ℕ) :
    values k (f x) (f y)=values k (f X) (f Y) := by
  obtain ⟨j,i,r,l,jp,ji,or',ol,order⟩ := order_even np en dp ed
  have rl : 2^j*r ≠ 2^i*l := by
    rcases order with ⟨e,g⟩|⟨e,g⟩
    · rw [←e,←g];exact nd
    · rw [←e,←g];exact nd.symm
  apply orbit D f hf (m:=r) (n:=2^(i-j)*l) (l:=2) om
    (Nat.pow_pos (by decide : 0<2) (n:=j)) zm _ p q k
  intro u v a
  obtain ⟨b⟩ := base D om a.cx a.cy (zm u v a) a.nt
  have z : ZS u v (2^j*r)=0 ∧ ZS u v (2^i*l)=0 := by
    rcases order with ⟨e,g⟩|⟨e,g⟩
    · rw [←e,←g];exact ⟨zn u v a,zd u v a⟩
    · rw [←e,←g];exact ⟨zd u v a,zn u v a⟩
  exact ⟨_,even_edge b a.cx a.cy a.nt jp ji or' ol rl z.1 z.2⟩

theorem by_parity (f : R →+* F) (hf : Function.Injective f)
    (P : Pt D a b c x y) (Q : Pt D a b c X Y) (ap : a≠0) (bp : b≠0)
    (cp : c≠0) (ab : a<b) (bc : b<c) (odd : Odd a ∨ Odd b ∨ Odd c)
    (mix : ¬ (Odd a ∧ Odd b ∧ Odd c)) (k : ℕ) :
    values k (f x) (f y) = values k (f X) (f Y) := by
  have ac := ab.trans bc
  have za : ∀ x y, Pt D a b c x y → ZS x y a=0 := fun _ _ r => r.za
  have zb : ∀ x y, Pt D a b c x y → ZS x y b=0 := fun _ _ r => r.zb
  have zc : ∀ x y, Pt D a b c x y → ZS x y c=0 := fun _ _ r => r.zc
  by_cases oa : Odd a
  · by_cases ob : Odd b
    · have nc : ¬Odd c := fun oc =>
        mix ⟨oa,ob,oc⟩
      exact first_case f hf P Q oa ob ab cp nc za zb zc _
    by_cases oc : Odd c
    · exact first_case f hf P Q oa oc ac bp ob za zc zb _
    exact second_case f hf P Q oa bp ob cp oc bc.ne za zb zc _
  by_cases ob : Odd b
  · by_cases oc : Odd c
    · exact first_case f hf P Q ob oc bc ap oa zb zc za _
    exact second_case f hf P Q ob ap oa cp oc ac.ne zb za zc _
  have oc := (odd.resolve_left oa).resolve_left ob
  exact second_case f hf P Q oc ap oa bp ob ab.ne zc za zb _

end MSW.Place.ZCyclo

namespace MSW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {a b c : ℕ} {F : Type*} [Field F]

/-- Signed local uniqueness over a cyclotomic residue pair. -/
theorem zcyclo_values (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
    (ha : 0<a) (hb : 0<b) (bc : b<c) (cop : (a.gcd b).gcd c=1) (mix : 2 ∣ a*b*c)
    (f : R →+* F) (hf : Function.Injective f) (x y X Y : R)
    (cx : D.rd x^3=1) (cy : D.rd y^3=1) (cX : D.rd X^3=1) (cY : D.rd Y^3=1)
    (p : SignedExceptional a b c (f x) (f y)) (q : SignedExceptional a b c (f X) (f Y)) :
    values (c-b) (f x) (f y)=values (c-b) (f X) (f Y) := by
  have P := ZCyclo.Pt.of_map hf cx cy p
  have Q := ZCyclo.Pt.of_map hf cX cY q
  refine ZCyclo.by_parity f hf P Q (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ _
  · simp only [Int.odd_iff]
    by_contra! h
    have t := Nat.dvd_gcd (Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ b by omega))
      (show 2 ∣ c by omega)
    omega
  · rw [Nat.prime_two.dvd_mul,Nat.prime_two.dvd_mul] at mix
    simp only [Int.odd_iff]
    omega

end MSW.Place
