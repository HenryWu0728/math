module

public import CKW.Multiple

@[expose] public section

noncomputable section
namespace CKW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 3] [PerfectRing k 3]
variable {t n m l : ℕ} {x y : R}

omit [CharP k 3] [PerfectRing k 3] in
theorem raise_eq (hn : n ≤ D.e) (hp : 0 < n) (hb : n ≤ m*3^l)
    (h : D.tr m x = D.tr m y) : D.tr n x ^ (3^l) = D.tr n y ^ (3^l) := by
  have := D.third_char hp hn
  have e := (((D.same.mp h).pow _).down hb).vanish
  rwa [map_pow,map_sub,sub_pow_expChar_pow,sub_eq_zero] at e

theorem coeff0 (hn : n ≤ D.e) (hp : 0 < n) {a : k} {z : D.Layer n}
    (ht : D.Ex x t) (tp : 0 < t) (h : D.co hn a + D.tr n x * z = 0) : a=0 := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hh : D.tr n (D.lf a+x*b)=0 := by rw [map_add,map_mul];exact h
  have hz := (D.vanish.mp hh).red hp
  simpa only [map_add,map_mul,ht.lo.red tp,zero_mul,add_zero,rd_lf] using hz

theorem coeff1 (hn : n ≤ D.e) (ht : D.Ex x t) (tp : 0 < t) (he : t < n)
    {a b : k} (h : D.co hn a + D.tr n x * D.co hn b = 0) : a=0 ∧ b=0 := by
  have ha := coeff0 hn (by omega) ht tp h
  rw [ha,map_zero,zero_add] at h
  refine ⟨ha,?_⟩
  have H : D.tr n (x*D.lf b)=0 := by rw [map_mul];exact h
  simpa using (ht.cancel ((D.vanish.mp H).down (show t+1 ≤ n by omega))).red (by decide)

theorem coeff2 (hn : n ≤ D.e) (ht : D.Ex x t) (tp : 0 < t) (he : 2*t < n)
    {a b c : k} (h : D.co hn a + D.tr n x * D.co hn b + D.tr n x ^2 * D.co hn c = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  rw [show D.co hn a + D.tr n x * D.co hn b + D.tr n x ^2 * D.co hn c =
    D.co hn a + D.tr n x*(D.co hn b+D.tr n x*D.co hn c) by ring] at h
  have ha := coeff0 hn (by omega) ht tp h
  rw [ha,map_zero,zero_add] at h
  have H : D.tr n (x*(D.lf b+x*D.lf c))=0 := by rw [map_mul,map_add,map_mul];exact h
  refine ⟨ha,coeff1 (show t+1 ≤ D.e by omega) ht tp (by omega) ?_⟩
  have hh := (ht.cancel ((D.vanish.mp H).down (show t+(t+1) ≤ n by omega))).vanish
  rw [map_add,map_mul] at hh;exact hh

end CKW.Place
noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical

omit [PerfectRing k 3] in
theorem fixed (h : p.A^3=p.A) : p.A=1 ∧ p.B=1 := by
  have hn : p.A+1 ≠ 0 := by intro e; apply p.hb; linear_combination p.h-e
  have hz : p.A*(p.A+1)*(p.A-1)=0 := by linear_combination h
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero p.ha hn))
  have h3 : (3:k)=0 := by exact CharP.cast_eq_zero k 3
  exact ⟨ha,sub_eq_zero.mp (by linear_combination p.h-ha-h3)⟩
