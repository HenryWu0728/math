module

public import CKW.Lead

@[expose] public section

noncomputable section
namespace CKW.Place
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 3] [PerfectRing k 3]
variable {t n m l : ℕ} {x y : R}

/-- Remaining precision after division by three, strictly above 2/3. -/
def cut (D : Place R k) := 2*D.e/3+1
def prec (D : Place R k) (s : ℕ) := max (D.e+D.cut) (D.e*(s+1)+1)

omit [CharP k 3] [PerfectRing k 3] in
lemma cut_le (D : Place R k) : D.cut ≤ D.e := by unfold cut; have := D.ep;omega

omit [CharP k 3] [PerfectRing k 3] in
lemma deeper (D : Place R k) (s : ℕ) : D.e < D.prec s := by unfold prec cut;omega

omit [CharP k 3] [PerfectRing k 3] in
lemma cut_bound (D : Place R k) (s : ℕ) : D.e+D.cut ≤ D.prec s := le_max_left _ _

omit [CharP k 3] [PerfectRing k 3] in
lemma pair_bound (D : Place R k) {s i : ℕ} (h : i ≤ s) : D.e*(i+1)+1 ≤ D.prec s :=
  le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)) _) (le_max_right _ _)

omit [CharP k 3] [PerfectRing k 3] in
lemma Ex.reject (h : D.Ex x t) (hh : D.Lo x n) (hn : t<n) : False := Nat.not_le_of_gt hn (h.le hh)

omit [PerfectRing k 3] in
lemma multi_rd (D : Place R k) (h : D.Lo (1+x^(3^(l+1))+y^(3^(l+1))) (D.e+D.cut)) :
    1+D.rd x+D.rd y=0 := by
  have hh := h.red (by have := D.ep;omega)
  exact eq_zero_of_pow_eq_zero (show (1+D.rd x+D.rd y)^(3^(l+1))=0 by
    simpa only [map_add,map_one,map_pow,add_pow_expChar_pow,one_pow] using hh)

omit [PerfectRing k 3] in
lemma multi_ex (D : Place R k) (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0)
    (h : D.Lo (1+x^(3^(l+1))+y^(3^(l+1))) (D.e+D.cut)) :
    D.Ex ((1+x+y)^(3^(l+1))) D.e := by
  have h0 := D.multi_rd h
  obtain ⟨g,he,hg⟩ := D.cube_bridge x y l
  have hg' : D.rd g ≠ 0 := by
    have hr : D.rd g = D.rd (G x y ^ (3^l)) := D.red_tr (by rw [map_pow,mapG];exact hg)
    rw [hr,map_pow,mapG,G_at h0]
    exact pow_ne_zero _ (mul_ne_zero hx hy)
  rw [← pow_succ] at he
  rw [he] at h
  apply (D.at_three.mul (D.at_unit hg')).neg.transfer (m:=D.e+D.cut)
  · rwa [sub_neg_eq_add]
  · unfold cut;omega

