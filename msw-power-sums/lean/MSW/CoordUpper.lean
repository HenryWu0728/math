module

public import MSW.CoordWalk
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace MSW.Coord
open Module
variable {R : Type} [CommRing R] [Algebra ℂ R]
  {a b c : ℕ} {A B C : ℂ} {x y t U V : R}

private def rect (a b : ℕ) (y t : R) (i : Fin b × Fin a) := y^i.1.val * t^i.2.val

private theorem spans (h : Binomial a b y t U V)
    (gen : ∀ w : R, ∃ k : ℂ, ∃ u v : R, w = algebraMap ℂ R k + u*y + v*t)
    (n i j : ℕ) (hij : a+b ≤ n+(i+j)) (w : R) :
    w*(y^i*t^j) ∈ Submodule.span ℂ (Set.range (rect a b y t)) := by
  induction n generalizing i j w with
  | zero =>
    have hz : y^i*t^j = 0 := by
      by_contra hn
      obtain ⟨r,s,hr,hs,e,-⟩ := h.reduce i j hn
      omega
    rw [hz,mul_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    by_cases hz : y^i*t^j = 0
    · rw [hz,mul_zero]
      exact Submodule.zero_mem _
    obtain ⟨r,s,hr,hs,e,⟨u,hu⟩,-⟩ := h.reduce i j hz
    obtain ⟨k,v,d,hv⟩ := gen (w*u)
    rw [hu, ←mul_assoc w,hv,show (algebraMap ℂ R k + v*y + d*t)*(y^r*t^s) =
      k • (y^r*t^s) + v*(y^(r+1)*t^s) + d*(y^r*t^(s+1)) by
        rw [Algebra.smul_def,pow_succ,pow_succ]; ring]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨r,hr⟩,⟨s,hs⟩),rfl⟩))
      (ih (r+1) s (by omega) v)) (ih r (s+1) (by omega) d)

theorem upper [Module.Finite ℂ R] (h : Binomial a b y t U V)
    (gen : ∀ w : R, ∃ k : ℂ, ∃ u v : R, w = algebraMap ℂ R k + u*y + v*t)
    (lo : a*b ≤ finrank ℂ R) :
    finrank ℂ R = a*b ∧ (∀ k : ℕ, t^k = 0 ↔ a+b-a.gcd b ≤ k) := by
  let v := rect a b y t
  have hs : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply top_unique
    intro w _
    simpa only [pow_zero,mul_one] using spans h gen (a+b) 0 0 (by omega) w
  have card : Fintype.card (Fin b × Fin a) = a*b := by simp [Nat.mul_comm]
  have eq : finrank ℂ R = a*b := by
    have hle : finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ _ := finrank_range_le_card v
    rw [hs,finrank_top,card] at hle
    exact Nat.le_antisymm hle lo
  have li := linearIndependent_of_top_le_span_of_card_eq_finrank (b:=v)
    hs.ge (card.trans eq.symm)
  exact ⟨eq,h.index (fun r s hr hs => li.ne_zero ((⟨r,hr⟩ : Fin b),(⟨s,hs⟩ : Fin a)))⟩

private theorem from_gen (gen : Algebra.adjoin ℂ ({x,y,t} : Set R) = ⊤)
    (hx : ∃ r : R, x = -1 + r*t) (w : R) :
    ∃ k : ℂ, ∃ u v : R, w = algebraMap ℂ R k + u*y + v*t := by
  obtain ⟨r,rfl⟩ := hx
  have hw : w ∈ Algebra.adjoin ℂ ({-1+r*t,y,t} : Set R) := by rw [gen]; trivial
  induction hw using Algebra.adjoin_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨-1,0,r,by simp⟩
    · exact ⟨0,1,0,by simp⟩
    · exact ⟨0,0,1,by simp⟩
  | algebraMap k => exact ⟨k,0,0,by simp⟩
  | add z w _ _ i j =>
    obtain ⟨k,u,v,rfl⟩ := i
    obtain ⟨l,d,e,rfl⟩ := j
    exact ⟨k+l,u+d,v+e,by rw [map_add]; ring⟩
  | mul z w _ _ i j =>
    obtain ⟨k,u,v,hz⟩ := i
    obtain ⟨l,d,e,hw⟩ := j
    exact ⟨k*l,z*d+algebraMap ℂ R l*u,z*e+algebraMap ℂ R l*v,by
      rw [hz,hw,map_mul]; ring⟩

private def G (x : R) (i : ℕ) : R := ∑ j ∈ Finset.range i, (-x)^j

private theorem equation {i : ℕ} (hi : Odd i) (e : x^i + y^i + 1 = algebraMap ℂ R A*t^i) :
    y^i = algebraMap ℂ R A*t^i + G x i*(-x-1) := by
  rw [G,geom_sum_mul,hi.neg_pow,← e]
  ring

private theorem solve (ha : 0<a) (hab : a<b) (hbc : b<c) (ob : Odd b) (oc : Odd c)
    (f : R →ₐ[ℂ] ℂ) (h : ∀ r, f r ≠ 0 → IsUnit r)
    (fx : f x = -1) (fy : f y = 0) (ft : f t = 0)
    (D : Chart a b c A B C (-1) 0 x y t) :
    ∃ r : R, f r = 0 ∧ -x-1 = r*t^b := by
  let d := c-b
  have hd : d ≠ 0 := by unfold d; omega
  have hm : f (G x c - y^d * G x b) ≠ 0 := by
    simp [G,map_sum,fx,fy,zero_pow hd,show c ≠ 0 by omega]
  obtain ⟨s,hs⟩ := (h _ hm).exists_right_inv
  refine ⟨s*(algebraMap ℂ R B*y^d - algebraMap ℂ R C*t^d),by
    simp [fy,ft,zero_pow hd],?_⟩
  have H := equation oc D.ec
  have hc : c = b+d := by unfold d; omega
  rw [show y^c=y^b*y^d by rw [← pow_add,←hc],equation ob D.eb,
      show t^c=t^b*t^d by rw [← pow_add,←hc]] at H
  linear_combination (-x-1)*(-hs) - s*H

theorem chart_upper [Module.Finite ℂ R]
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (oa : Odd a) (ob : Odd b) (oc : Odd c)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A^(b/a.gcd b) ≠ B^(a/a.gcd b))
    (f : R →ₐ[ℂ] ℂ) (h : ∀ r, f r ≠ 0 → IsUnit r)
    (fx : f x = -1) (fy : f y = 0) (ft : f t = 0)
    (D : Chart a b c A B C (-1) 0 x y t) (lo : a*b ≤ finrank ℂ R) :
    finrank ℂ R = a*b ∧ (∀ k : ℕ, t^k = 0 ↔ a+b-a.gcd b ≤ k) := by
  obtain ⟨r,fr,er⟩ := solve ha hab hbc ob oc f h fx fy ft D
  let u := algebraMap ℂ R A + G x a*r*t^(b-a)
  let v := algebraMap ℂ R B + G x b*r
  have fu : f u = A := by simp [u,fr]
  have fv : f v = B := by simp [v,fr]
  have h1 : y^a = u*t^a := by
    rw [equation oa D.ea,er]
    unfold u
    rw [add_mul, mul_assoc (G x a*r), ← pow_add, Nat.sub_add_cancel hab.le]
    ring
  have h2 : y^b = v*t^b := by
    rw [equation ob D.eb,er]; unfold v; ring
  have hx : ∃ q : R, x = -1 + q*t := by
    refine ⟨-r*t^(b-1),?_⟩
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    linear_combination -er
  exact upper (U:=u) (V:=v) (y:=y)
    ⟨ha,hab,h1,h2,h _ (fu ▸ hA),h _ (fv ▸ hB),
     h _ (by rw [map_sub,map_pow,map_pow,fu,fv]; exact sub_ne_zero.mpr hAB)⟩
    (from_gen D.gen hx) lo

end MSW.Coord
