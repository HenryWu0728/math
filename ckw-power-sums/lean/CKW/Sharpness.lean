module

public import CKW.Endpoint

@[expose] public section

noncomputable section
namespace CKW
variable {a b c : ℕ}

namespace Sharp

def Attained (a b c s : ℕ) (x y : K₃) : Prop :=
  0<a ∧ a<b ∧ b<c ∧ Nat.gcd (Nat.gcd a b) c=1 ∧ 6 ∣ a*b*c ∧ Mixed a b c ∧
  spacing a b c=s ∧ ‖x‖=1 ∧ ‖y‖=1 ∧
  min (v3 (S x y a)) (min (v3 (S x y b)) (v3 (S x y c))) = ↑(threshold s)

lemma achieve {s : ℕ} (ha : 0<a) (ab : a<b) (bc : b<c)
    (hg : Nat.gcd (Nat.gcd a b) c=1) (hd : 6 ∣ a*b*c) (hm : Mixed a b c)
    (hs : spacing a b c=s) (x y : K₃) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (za : (threshold s : WithTop ℝ) ≤ v3 (S x y a))
    (zb : (threshold s : WithTop ℝ) ≤ v3 (S x y b))
    (zc : (threshold s : WithTop ℝ) ≤ v3 (S x y c)) : Attained a b c s x y := by
  refine ⟨ha,ab,bc,hg,hd,hm,hs,hx,hy,le_antisymm ?_ (le_min za (le_min zb zc))⟩
  rw [← hs]
  exact bound ha ab bc hm x y hx hy

lemma index_one {a : ℕ} (ha : ¬3 ∣ a) : vIndex (3*a)=1 ∧ coreIndex (3*a)=a := by
  rw [mul_comm];exact core_aux ha 1

lemma index_zero {a : ℕ} (ha : ¬3 ∣ a) : vIndex a=0 ∧ coreIndex a=a := by
  simpa using core_aux ha 0

theorem at_zero : ∃ x y, Attained 3 8 33 0 x y ∧ S x y 8=0 := by
  obtain ⟨x,y,hx,hy,h8,h⟩ := zero_example
  obtain ⟨v,w⟩ := index_one (by decide : ¬3 ∣ 11)
  obtain ⟨u,r⟩ := index_one (by decide : ¬3 ∣ 1)
  have a := (index_zero (by decide : ¬3 ∣ 8)).1
  change vIndex 33=1 at v
  change coreIndex 33=11 at w
  change vIndex 3=1 at u
  change coreIndex 3=1 at r
  have hm : Mixed 3 8 33 := by unfold Mixed;omega
  have hs : spacing 3 8 33=0 := by
    simp only [spacing,gap,u,v,a,w,r]
    norm_num
    exact (index_zero (by decide : ¬3 ∣ 10)).1
  exact ⟨x,y,achieve (by decide) (by decide) (by decide) (by decide) (by decide) hm hs
    x y hx hy (v3_ge.mpr (h _ (by simp))) (v3_ge.mpr (h _ (by simp))) (v3_ge.mpr (h _ (by simp))),h8⟩

theorem at_positive (s : ℕ) (hs : 0<s) :
    ∃ x y, Attained 1 6 (3*(2+3^s)) s x y ∧ S x y 1=0 ∧ S x y 6=0 := by
  obtain ⟨x,y,hx,hy,h1,h6,px,py,pz⟩ := sixth_pair
  have hq := dvd_pow_self 3 hs.ne'
  have hp : 0 < 3^s := by positivity
  obtain ⟨v,w⟩ := index_one (by omega : ¬3 ∣ 2+3^s)
  obtain ⟨u,r⟩ := index_one (by decide : ¬3 ∣ 2)
  change vIndex 6=1 at u
  change coreIndex 6=2 at r
  have a := (index_zero (by decide : ¬3 ∣ 1)).1
  have hm : Mixed 1 6 (3*(2+3^s)) := by unfold Mixed;omega
  have hsp : spacing 1 6 (3*(2+3^s))=s := by
    have H : vIndex (3^s)=s := Nat.multiplicity_prime_pow _
    simp [spacing,gap,v,w,u,r,a,H]
  have cast (j : ℕ) : S (inc x) (inc y) j=inc (S x y j) := by simp [S]
  have e1 : S (inc x) (inc y) 1=0 := by rw [cast,h1,map_zero]
  have e6 : S (inc x) (inc y) 6=0 := by rw [cast,h6,map_zero]
  refine ⟨_,_,achieve (by decide) (by decide) (by omega) (by simp) (by omega) hm hsp
    _ _ hx hy ?_ ?_ ?_,e1,e6⟩
  · rw [e1]; simp [v3]
  · rw [e6]; simp [v3]
  · apply v3_ge.mpr
    rw [cast,scale,max_eq_right (by omega : 5 ≤ 3*(s+1)),mul_comm 3 (s+1),pow_mul]
    have H := div_bound (sixth_div h6 px py pz s hs)
    rw [map_pow,map_ofNat,norm_pow] at H
    exact pow_le_pow_left₀ (norm_nonneg _) H _

end Sharp

/-- Theorem 6.1, sharpness with the two explicit families of indices. -/
theorem sharpness (s : ℕ) :
    ∃ (a b c : ℕ) (x y : K₃), Sharp.Attained a b c s x y := by
  by_cases h : s=0
  · subst s
    obtain ⟨x,y,hxy,_⟩ := Sharp.at_zero
    exact ⟨3,8,33,x,y,hxy⟩
  obtain ⟨x,y,hxy,_⟩ := Sharp.at_positive s (Nat.pos_of_ne_zero h)
  exact ⟨1,6,3*(2+3^s),x,y,hxy⟩
