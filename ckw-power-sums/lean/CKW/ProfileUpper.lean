module
public import CKW.ProfileBridge
public import CKW.ProfileD
public import CKW.ProfileEntry

@[expose] public section
noncomputable section
namespace CKW.Profile
open scoped NNReal

/-- The value of the triple in the order of its degree valuations. -/
def score (m d e l r : ℕ) (x y : K₃) : WithTop ℝ :=
  min (v3 (S x y m)) (min (v3 (S x y (d*3^(l+1)))) (v3 (S x y (e*3^(l+r+1)))))

def level (h : ℕ) : WithTop ℝ := ↑(1+1/(3*(h:ℝ)) : ℝ)

variable {R k : Type} [CommRing R] [IsDomain R] [Field k] {D : Place R k}
  {i : R →+* O} {j : k →+* F}

/-- Truncate at twice the ramification index to include exact zeros. -/
private def Cut (e : ℕ) (v : WithTop ℝ) : Prop :=
  ∃ n : ℕ, ↑((n:ℝ)/e) ≤ v ∧ (n < 2*e → v ≤ ↑((n:ℝ)/e))

private theorem cut_min {e : ℕ} {v w : WithTop ℝ} (a : Cut e v) (b : Cut e w) :
    Cut e (min v w) := by
  rcases le_total v w with h|h
  · rw [min_eq_left h]; exact a
  · rw [min_eq_right h]; exact b

private theorem cut (br : Bridge D i j) (x : R) :
    Cut D.e (v3 ((O.subtype.comp i) x)) := by
  by_cases hx : x = 0
  · refine ⟨2*D.e,(br.depth _ _).mpr ?_,fun h => (lt_irrefl _ h).elim⟩
    rw [hx];exact D.lzero _
  obtain ⟨n,ex⟩ := D.at_some hx
  rw [br.value ex]
  exact ⟨n,le_rfl,fun _ => le_rfl⟩

private theorem estimate {e h n : ℕ} (ep : 0 < e) (hp : 0 < h) (b : (3*h)*n ≤ e) :
    ↑(((e+n:ℕ):ℝ)/e) ≤ level h := by
  have e' : 0 < (e:ℝ) := Nat.cast_pos.mpr ep
  have h' : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  have b' : 3*(h:ℝ)*n ≤ e := by exact_mod_cast b
  rw [level,WithTop.coe_le_coe,Nat.cast_add,add_div,div_self e'.ne']
  exact add_le_add le_rfl ((div_le_div_iff₀ e' (by positivity)).mpr (by linarith))


variable {m d e l r : ℕ}

theorem max_upper (hm : ¬3∣m) (hd : ¬3∣d) (he : ¬3∣e) (hr : 0<r)
    (x y : K₃) (hx : ‖x‖₊=1) (hy : ‖y‖₊=1) :
    score m d e l r x y ≤ 1 ∨
      ∃ (ξ η : F) (h : ℕ) (z : F), Entry m d e l r ξ η h z ∧ score m d e l r x y ≤ level h := by
  let X : O := ⟨x,hx.le⟩
  let Y : O := ⟨y,hy.le⟩
  refine finite_stage X Y 0 0 ?_
  intro R k _ _ _ _ _ _ _ D i j br a b _ _ ha hb _ _
  have na : D.rd a ≠ 0 := by
    rw [← map_ne_zero_iff j j.injective,← br.comm,ha]
    exact (rd_ne _).mpr hx
  have nb : D.rd b ≠ 0 := by
    rw [← map_ne_zero_iff j j.injective,← br.comm,hb]
    exact (rd_ne _).mpr hy
  have tr (q : ℕ) : (O.subtype.comp i) (S a b q) = S x y q := by
    simp only [S,map_add,map_one,map_pow,RingHom.comp_apply,ha,hb];rfl
  have ca (q : ℕ) : Cut D.e (v3 (S x y q)) := by rw [← tr];exact cut br _
  obtain ⟨N,g,f⟩ := cut_min (ca m) (cut_min (ca (d*3^(l+1))) (ca (e*3^(l+r+1))))
  have ep := D.ep
  by_cases lo : N ≤ D.e
  · left
    apply (f (by omega)).trans
    change ↑((N:ℝ)/D.e) ≤ (↑(1:ℝ) : WithTop ℝ)
    rw [WithTop.coe_le_coe,div_le_one (Nat.cast_pos.mpr ep)]
    exact_mod_cast lo
  right
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show D.e ≤ N by omega)
  have np : 0<n := by omega
  simp only [le_min_iff,← tr,br.depth] at g
  obtain ⟨b',B,trb⟩ := D.adjust_at (by omega) na nb hm g.1
  obtain ⟨h,z,p,hbnd⟩ := upper B hd he hr np
    (Place.change_y trb g.2.1) (Place.change_y trb g.2.2)
  refine ⟨_,_,h,_,p.map j,(f ?_).trans (estimate ep p.pos hbnd)⟩
  have := Nat.mul_le_mul_right n (show 3 ≤ 3*h by have := p.pos;omega)
  omega

end CKW.Profile
