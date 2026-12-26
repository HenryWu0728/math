module

public import MSW.Invariants
public import MSW.DVR

@[expose] public section
noncomputable section
namespace MSW

variable {a b c : ℕ} {F G : Type*} [Field F] [Field G] {x y : F}

structure Point (a b c : ℕ) (x y : F) : Prop where
  hx : x ≠ 0
  hy : y ≠ 0
  za : S x y a = 0
  zb : S x y b = 0
  zc : S x y c = 0

def Torsion (x y : F) : Prop := ∃ n : ℕ, 0 < n ∧ x^n = 1 ∧ y^n = 1

structure Exceptional (a b c : ℕ) (x y : F)  : Prop extends Point a b c x y where
  nt : ¬ Torsion x y

def values (d : ℕ) (x y : F) : F × F × F × F :=
  ((x+y+1)^3/(x*y), (x+y+1)*(x*y+x+y)/(x*y), (x*y+x+y)^3/(x*y)^2,
    ((y^d-1)*(1-x^d)*(x^d-y^d))^2/(x*y)^(2*d))

theorem values_swap (d : ℕ) (x y : F) : values d y x = values d x y := by
  simp only [values, Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem values_div (d : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    values d (1/x) (y/x) = values d x y := by
  simp only [values, Prod.mk.injEq, mul_pow, div_pow, one_pow, mul_comm 2 d, pow_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem Exceptional.swap (p : Exceptional a b c x y) : Exceptional a b c y x := by
  refine ⟨⟨p.hy,p.hx,?_,?_,?_⟩,?_⟩
  · simpa only [S,add_right_comm] using p.za
  · simpa only [S,add_right_comm] using p.zb
  · simpa only [S,add_right_comm] using p.zc
  · rintro ⟨n,hn,h1,h2⟩
    exact p.nt ⟨n,hn,h2,h1⟩

theorem Exceptional.div (p : Exceptional a b c x y) : Exceptional a b c (1/x) (y/x) := by
  have hx := p.hx
  have fix (n : ℕ) (e : S x y n = 0) : S (1/x) (y/x) n = 0 := by
    unfold S at *
    rw [div_pow,div_pow,one_pow]
    field_simp
    linear_combination e
  refine ⟨⟨div_ne_zero one_ne_zero hx,div_ne_zero p.hy hx,
    fix _ p.za,fix _ p.zb,fix _ p.zc⟩,?_⟩
  rintro ⟨n,hn,h1,h2⟩
  rw [div_pow,one_pow,div_eq_iff (pow_ne_zero n hx),one_mul] at h1
  rw [div_pow,← h1,div_one] at h2
  exact p.nt ⟨n,hn,h1.symm,h2⟩

theorem Exceptional.map (p : Exceptional a b c x y) (f : F →+* G) :
    Exceptional a b c (f x) (f y) := by
  have fix (n : ℕ) (e : S x y n = 0) : S (f x) (f y) n = 0 := by
    simpa only [S,map_add,map_pow,map_zero,map_one] using congrArg f e
  refine ⟨⟨(map_ne_zero_iff f f.injective).mpr p.hx,
    (map_ne_zero_iff f f.injective).mpr p.hy,fix _ p.za,fix _ p.zb,fix _ p.zc⟩,?_⟩
  rintro ⟨n,hn,h1,h2⟩
  exact p.nt ⟨n,hn,f.injective (by rw [map_pow,map_one,h1]),
    f.injective (by rw [map_pow,map_one,h2])⟩

def Normal {F : Type*} [NormedField F] (x y : F) : Prop := ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1

theorem normalize {F : Type*} [NormedField F] {x y : F}
    (p : Exceptional a b c x y) (d : ℕ) :
    ∃ u v : F, Exceptional a b c u v ∧ Normal u v ∧ values d u v = values d x y := by
  have aux {s t : F} (q : Exceptional a b c s t) (le : ‖t‖ ≤ ‖s‖) :
      ∃ u v : F, Exceptional a b c u v ∧ Normal u v ∧ values d u v = values d s t := by
    rcases le_or_gt ‖s‖ 1 with l|l
    · exact ⟨s,t,q,⟨l,le.trans l⟩,rfl⟩
    have hs := norm_pos_iff.mpr q.hx
    exact ⟨_,_,q.div,⟨by rw [norm_div,norm_one]; exact (div_le_one hs).mpr l.le,
      by rw [norm_div]; exact (div_le_one hs).mpr le⟩,values_div d q.hx q.hy⟩
  rcases le_total ‖y‖ ‖x‖ with le|le
  · exact aux p le
  rw [← values_swap d x y]
  exact aux p.swap le
end MSW
