module

public import MSW.BelowCycloOrbit
public import MSW.BelowCycloDouble

@[expose] public section

/-! Uniqueness of the projective orbit above the two cyclotomic residue
points at mixed parity. The proof uses integral estimates throughout. -/
noncomputable section
namespace MSW.Place
open Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {a b c m n d j i h : ℕ} {x y X Y : R}
variable {F : Type*} [Field F]

namespace Cyclo

theorem even_data (np : 0<n) (en : ¬Odd n) :
    ∃ i d : ℕ, 0 < i ∧ Odd d ∧ n=2^i*d := by
  obtain ⟨i,d,nd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd np.ne' 2 (by decide)
  rw [Nat.not_odd_iff] at en
  exact ⟨i,d,Nat.pos_of_ne_zero (by intro h;rw [h,pow_zero,one_mul] at e;omega),
    Nat.odd_iff.mpr (by omega),e⟩

theorem order_even (np : 0<n) (en : ¬Odd n) (dp : 0<d) (ed : ¬Odd d) :
    ∃ j i r l : ℕ, 0 < j ∧ j ≤ i ∧ Odd r ∧ Odd l ∧
      ((n=2^j*r ∧ d=2^i*l) ∨ (d=2^j*r ∧ n=2^i*l)) := by
  obtain ⟨j,r,jp,or',er⟩ := even_data np en
  obtain ⟨i,l,ip,ol,el⟩ := even_data dp ed
  rcases le_total j i with h|h
  · exact ⟨j,i,r,l,jp,h,or',ol,.inl ⟨er,el⟩⟩
  · exact ⟨i,j,l,r,ip,h,ol,or',.inr ⟨el,er⟩⟩

variable {D : Place R k} [CharP k 2] [PerfectRing k 2] [CharZero R]

theorem first_case (f : R →+* F) (hf : Function.Injective f)
    (p : Pt D a b c x y) (q : Pt D a b c X Y)
    (om : Odd m) (on' : Odd n) (mn : m<n) (dp : 0<d) (ed : ¬Odd d)
    (zm : ∀ x y, Pt D a b c x y → S x y m=0)
    (zn : ∀ x y, Pt D a b c x y → S x y n=0)
    (zd : ∀ x y, Pt D a b c x y → S x y d=0) (k : ℕ) :
    values k (f x) (f y)=values k (f X) (f Y) := by
  obtain ⟨j,l,jp,ol,rfl⟩ := even_data dp ed
  apply orbit D f hf (m:=m) (n:=n) (l:=1) om (by decide : 0<1) zm _ p q k
  intro u v r
  obtain ⟨b⟩ := base D om r.cx r.cy (zm u v r) r.nt
  exact ⟨b.t,by rw [pow_one,pow_one];exact odd_edge b r.cx r.cy on' mn (zn u v r) jp ol (zd u v r)⟩

theorem second_case (f : R →+* F) (hf : Function.Injective f)
    (p : Pt D a b c x y) (q : Pt D a b c X Y)
    (om : Odd m) (np : 0<n) (en : ¬Odd n) (dp : 0<d) (ed : ¬Odd d) (nd : n≠d)
    (zm : ∀ x y, Pt D a b c x y → S x y m=0)
    (zn : ∀ x y, Pt D a b c x y → S x y n=0)
    (zd : ∀ x y, Pt D a b c x y → S x y d=0) (k : ℕ) :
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
  have z : S u v (2^j*r)=0 ∧ S u v (2^i*l)=0 := by
    rcases order with ⟨e,g⟩|⟨e,g⟩
    · rw [←e,←g];exact ⟨zn u v a,zd u v a⟩
    · rw [←e,←g];exact ⟨zd u v a,zn u v a⟩
  exact ⟨_,even_edge b a.cx a.cy a.nt jp ji or' ol rl z.1 z.2⟩

end Cyclo

theorem cyclo_values (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
    (deg : CKW.Degrees a b c) (mix : 2 ∣ a*b*c)
    (f : R →+* F) (hf : Function.Injective f) (x y X Y : R)
    (cx : D.rd x^3=1) (cy : D.rd y^3=1) (cX : D.rd X^3=1) (cY : D.rd Y^3=1)
    (p : Exceptional a b c (f x) (f y)) (q : Exceptional a b c (f X) (f Y)) :
    values (b-a) (f x) (f y)=values (b-a) (f X) (f Y) := by
  have P := Pt.of_map hf cx cy p
  have Q := Pt.of_map hf cX cY q
  have za : ∀ x y, Pt D a b c x y → S x y a=0 := fun _ _ r => r.za
  have zb : ∀ x y, Pt D a b c x y → S x y b=0 := fun _ _ r => r.zb
  have zc : ∀ x y, Pt D a b c x y → S x y c=0 := fun _ _ r => r.zc
  have ap := deg.ap
  have bp := ap.trans deg.ab
  have cp := bp.trans deg.bc
  have ac := deg.ab.trans deg.bc
  by_cases oa : Odd a
  · by_cases ob : Odd b
    · have nc : ¬Odd c := fun oc =>
        Nat.not_even_iff_odd.mpr ((oa.mul ob).mul oc) (even_iff_two_dvd.mpr mix)
      exact first_case f hf P Q oa ob deg.ab cp nc za zb zc _
    by_cases oc : Odd c
    · exact first_case f hf P Q oa oc ac bp ob za zc zb _
    exact second_case f hf P Q oa bp ob cp oc deg.bc.ne za zb zc _
  by_cases ob : Odd b
  · by_cases oc : Odd c
    · exact first_case f hf P Q ob oc deg.bc ap oa zb zc za _
    exact second_case f hf P Q ob ap oa cp oc ac.ne zb za zc _
  have oc : Odd c := by
    by_contra nc
    have h := Nat.dvd_gcd (Nat.dvd_gcd
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp oa))
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ob)))
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp nc))
    rw [deg.gcd] at h
    omega
  exact second_case f hf P Q oc ap oa bp ob deg.ab.ne zc za zb _

end MSW.Place
