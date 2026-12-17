module

public import CKW.Order

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical

def weight (s t i : ℕ) := D.e*(s-i)+t*p.jump i

omit [CharP k 3] [PerfectRing k 3] in
theorem adjacent {j : ℕ} (tp : 0 < t) (hij : i < j) (hjs : j ≤ s)
    (h1 : p.weight s t i ≤ p.weight s t (i+1))
    (h2 : p.weight s t j ≤ p.weight s t (j-1)) : j=i+1 := by
  by_contra hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hli : i+1 ≤ l := by omega
  simp only [weight,Nat.add_sub_cancel,Nat.succ_eq_add_one] at h1 h2
  rw [show s-i = s-(i+1)+1 by omega,Nat.mul_add,Nat.mul_one] at h1
  rw [show s-l = s-(l+1)+1 by omega,Nat.mul_add,Nat.mul_one] at h2
  have hi := p.jump_bound i
  have hi' := p.jump_bound (i+1)
  have hl := p.jump_bound l
  have hl' := p.jump_bound (l+1)
  have h := Nat.pow_le_pow_right (n:=3) (by decide) hli
  rw [pow_succ] at hi' hl' h
  have a : 0 < (3:ℕ)^i := by positivity
  have d : t*(p.jump (i+1)+p.jump l) < t*(p.jump (l+1)+p.jump i) :=
    Nat.mul_lt_mul_of_pos_left (by omega) tp
  simp only [Nat.mul_add] at d
  omega

omit [CharP k 3] [PerfectRing k 3] in
theorem tie_index (tp : 0 < t) (he : 2*t < D.e)
    (hall : ∀ i ≤ s, D.Ex (p.term s b i) (p.weight s t i))
    (hsum : D.Lo (∑ i ∈ Finset.range (s+1), p.term s b i) (D.e*(s+1)+1)) :
    ∃ i < s, p.weight s t i = p.weight s t (i+1) := by
  let I := Finset.range (s+1)
  have hz : 0 ∈ I := Finset.mem_range.mpr (by omega)
  obtain ⟨i,hi,hmin⟩ := I.exists_min_image (p.weight s t) ⟨0,hz⟩
  have hi' : i ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hi0 := hmin 0 hz
  have hw0 : p.weight s t 0 = D.e*s+t*2 := by simp [weight]
  rw [hw0] at hi0
  have hex : ∃ j ∈ I, j ≠ i ∧ p.weight s t j = p.weight s t i := by
    by_contra! ha
    have hg : D.Lo (∑ j ∈ I.erase i, p.term s b j) (p.weight s t i + 1) := by
      apply Finset.dvd_sum
      intro j hj
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
      exact (hall j (Nat.le_of_lt_succ (Finset.mem_range.mp hm))).lo.down
        (lt_of_le_of_ne (hmin j hm) (Ne.symm (ha j hm hne)))
    have H := (hall i hi').plus hg (Nat.lt_succ_self _)
    rw [Finset.add_sum_erase _ _ hi] at H
    have := H.le hsum
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  obtain ⟨j,hj,hne,hj'⟩ := hex
  have hj0 : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := p.adjacent tp h hi'
      (hj'.trans_le (hmin _ (Finset.mem_range.mpr (by omega))))
      (hmin _ (Finset.mem_range.mpr (by omega)))
    exact ⟨j,by omega,hh ▸ hj'⟩
  · have hh := p.adjacent tp h hj0 (hmin _ (Finset.mem_range.mpr (by omega)))
      (hj'.trans_le (hmin _ (Finset.mem_range.mpr (by omega))))
    exact ⟨i,by omega,hh ▸ hj'.symm⟩

theorem tie {H : ℕ} (ht : D.Ex p.T t) (he : D.e = t*H) (hh : 2 < H)
    (hs : 0 < s) (hb : ¬3 ∣ b)
    (hz : D.Lo (p.eval p.A p.B (1+3^s*b)) (D.e*(s+1)+1)) :
    ∃ i < s, 0 < i ∧ 2*3^i ≤ H+1 ∧ H ≤ 2*3^i+1 := by
  have tp := ht.le p.small
  have he' : 2*t < D.e := by rw [he,mul_comm 2]; exact Nat.mul_lt_mul_of_pos_left hh tp
  rw [← p.sum_term] at hz
  obtain ⟨i,hi,eq⟩ := p.tie_index tp he' (fun _ h ↦ p.term_exact ht he' hs hb h) hz
  unfold weight at eq
  rw [show s-i=s-(i+1)+1 by omega,Nat.mul_add,Nat.mul_one,add_assoc,he,← Nat.mul_add] at eq
  have htie := Nat.mul_left_cancel tp (Nat.add_left_cancel eq)
  have h0 := p.jump_bound i
  have h1 := p.jump_bound (i+1)
  rw [pow_succ] at h1
  refine ⟨i,hi,?_,by omega,by omega⟩
  by_contra! hi0
  have : i = 0 := by omega
  subst i; rw [jump_zero] at htie; rw [pow_zero] at h1; omega
