module
public import MSW.BezChain

@[expose] public section
noncomputable section
namespace MSW.Bez
open MvPolynomial
variable {a b c d : ℕ} {A B C D : P4}

/-!
Removing a positive-degree last generator from a homogeneous system with
only Koszul relations. For a relation on the shorter list, the extra
coefficients of a Koszul presentation give another such relation of
smaller total degree.
-/

def part (n s : ℕ) (f : P4) : P4 :=
  if s ≤ n then homogeneousComponent (n-s) f else 0

lemma part_sub (n s : ℕ) (p q : P4) :
    part n s (p-q) = part n s p - part n s q := by unfold part; split <;> simp

lemma part_add (n s : ℕ) (p q : P4) :
    part n s (p+q) = part n s p + part n s q := by unfold part; split <;> simp

lemma part_neg (n s : ℕ) (p : P4) : part n s (-p) = -part n s p := by
  unfold part; split <;> simp

lemma part_mul (hf : A.IsHomogeneous a) (n s : ℕ) (q : P4) :
    part n s (A*q) = A * part n (s+a) q := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add,part_add,part_add,hp,hq,mul_add]
  | monomial t r =>
    have hm := isHomogeneous_monomial (σ:=Fin 4) (d:=t) r rfl
    unfold part
    rw [homogeneousComponent_of_mem (hf.mul hm),homogeneousComponent_of_mem hm]
    split_ifs <;> first | rfl | omega | simp

lemma part_zero (n s : ℕ) : part n s 0 = 0 := by simp [part]

lemma part_succ (n s : ℕ) (p : P4) : part (n+1) (s+1) p = part n s p := by
  simp [part]

lemma part_shift (hs : d ≤ n) (s : ℕ) (p : P4) : part n (s+d) p = part (n-d) s p := by
  unfold part
  rw [show n-(s+d) = n-d-s by omega]
  split_ifs <;> first | rfl | omega

lemma sum_parts (p : P4) (s n : ℕ) (h : s+p.totalDegree < n) :
    ∑ k ∈ Finset.range n, part k s p = p := by
  rw [show n = s + (n-s) by omega, Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range s, part k s p = 0 := by
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hk))
  rw [hz, zero_add]
  simp only [part, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  refine (Finset.sum_subset (s₁:=Finset.range (p.totalDegree+1))
    (Finset.range_mono (show p.totalDegree+1 ≤ n-s by omega)) ?_).symm.trans
      (sum_homogeneousComponent p)
  intro i _ hi
  apply homogeneousComponent_eq_zero
  simp only [Finset.mem_range] at hi
  omega

lemma relation4 (h : Isolated A B C D) {f g u v : P4}
    (e : A*f + B*g + C*u + D*v = 0) :
    ∃ p q r i j k : P4, f = -(B*p) - C*q - D*i ∧ g = A*p - C*r - D*j ∧
      u = A*q + B*r - D*k ∧ v = A*i + B*j + C*k := by
  have hz : Mod (⊥ : Ideal P4) (d1 A B C D ![f,g,u,v]) := by
    intro i
    fin_cases i
    simpa [d1] using e
  obtain ⟨w,hw⟩ := koszul_four h _ hz
  refine ⟨w 0,w 1,w 3,w 2,w 4,w 5,?_,?_,?_,?_⟩
  · symm; simpa [d2,sub_eq_zero] using hw 0
  · symm; simpa [d2,sub_eq_zero] using hw 1
  · symm; simpa [d2,sub_eq_zero] using hw 2
  · symm; simpa [d2,sub_eq_zero] using hw 3

lemma relation3_part (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b)
    (hc : C.IsHomogeneous c) (hd : D.IsHomogeneous 1)
    (h : Isolated A B C D) (n : ℕ) {f g u : P4} (e : A*f + B*g + C*u = 0) :
    ∃ p q r : P4, part n a f = -(B*p) - C*q ∧ part n b g = A*p - C*r ∧
      part n c u = A*q + B*r := by
  induction n generalizing f g u with
  | zero =>
    obtain ⟨p,q,r,i,j,k,h1,h2,h3,_⟩ :=
      relation4 h (v:=0) (by rw [e, mul_zero, add_zero])
    refine ⟨part 0 (a+b) p,part 0 (a+c) q,part 0 (b+c) r,?_,?_,?_⟩
    · rw [h1,part_sub,part_sub,part_neg,part_mul hb,part_mul hc,part_mul hd]
      simp [part]
    · rw [h2,part_sub,part_sub,part_mul ha,part_mul hc,part_mul hd,add_comm b a]
      simp [part]
    · rw [h3,part_sub,part_add,part_mul ha,part_mul hb,part_mul hd,add_comm c a,add_comm c b]
      simp [part]
  | succ n ih =>
    obtain ⟨p,q,r,i,j,k,h1,h2,h3,h4⟩ :=
      relation4 h (f:=f) (g:=g) (u:=u) (v:=0) (by rw [e, mul_zero, add_zero])
    obtain ⟨p',q',r',h1',h2',h3'⟩ := ih h4.symm
    refine ⟨part (n+1) (a+b) p - D*p',part (n+1) (a+c) q - D*q',
      part (n+1) (b+c) r - D*r',?_,?_,?_⟩
    · rw [h1,part_sub,part_sub,part_neg,part_mul hb,part_mul hc,part_mul hd,part_succ,h1']
      ring
    · rw [h2,part_sub,part_sub,part_mul ha,part_mul hc,part_mul hd,add_comm b a,part_succ,h2']
      ring
    · rw [h3,part_sub,part_add,part_mul ha,part_mul hb,part_mul hd,add_comm c a,add_comm c b,
        part_succ,h3']
      ring

lemma relation3 (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b)
    (hc : C.IsHomogeneous c) (hd : D.IsHomogeneous 1)
    (h : Isolated A B C D) {f g u : P4} (e : A*f + B*g + C*u = 0) :
    ∃ p q r : P4, f = -(B*p) - C*q ∧ g = A*p - C*r ∧ u = A*q + B*r := by
  choose p q r hp hq hr using fun n ↦ relation3_part ha hb hc hd h n e
  let n := a+f.totalDegree+b+g.totalDegree+c+u.totalDegree+1
  refine ⟨∑ i ∈ Finset.range n, p i,∑ i ∈ Finset.range n, q i,∑ i ∈ Finset.range n, r i,?_,?_,?_⟩
  · rw [←sum_parts f a n (by unfold n; omega)]
    simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ←Finset.mul_sum]
  · rw [←sum_parts g b n (by unfold n; omega)]
    simp_rw [hq, Finset.sum_sub_distrib, ←Finset.mul_sum]
  · rw [←sum_parts u c n (by unfold n; omega)]
    simp_rw [hr, Finset.sum_add_distrib, ←Finset.mul_sum]

lemma regular_pair (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b)
    (hc : C.IsHomogeneous c) (hd : D.IsHomogeneous 1) (cp : 0<c)
    (h : Isolated A B C D) : Regular (Ideal.span {A}) B := by
  have main (n : ℕ) (f : P4) (hf : B*f ∈ Ideal.span {A}) : part n 0 f ∈ Ideal.span {A} := by
    induction n using Nat.strong_induction_on generalizing f with
    | ind n ih =>
      obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hf
      obtain ⟨p,q,r,_,hr,he⟩ := relation3 ha hb hc hd h (f:=-u) (g:=f) (u:=0)
        (by rw [hu]; ring)
      rw [hr,part_sub,part_mul ha,part_mul hc,zero_add,zero_add]
      apply Submodule.sub_mem
      · exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩
      · by_cases le : c ≤ n
        · have aux : B*r ∈ Ideal.span {A} :=
            Ideal.mem_span_singleton.mpr ⟨-q,by linear_combination -he⟩
          have hr' : part n c r = part (n-c) 0 r := by simp [part,le]
          rw [hr']
          apply Ideal.mul_mem_left
          exact ih (n-c) (by omega) r aux
        · simp [part, le]
  intro p hp
  rw [←sum_parts p 0 (p.totalDegree+1) (by omega)]
  exact Submodule.sum_mem _ fun n _ ↦ main n p hp

theorem regular_all (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b)
    (hc : C.IsHomogeneous c) (hd : D.IsHomogeneous 1) (bp : 0<b) (cp : 0<c)
    (h : Isolated A B C D) :
    Regular ⊥ A ∧ Regular (Ideal.span {A}) B ∧ Regular (Ideal.span {A,B}) C ∧
      Regular (Ideal.span {A,B,C}) D := by
  refine ⟨?_,regular_pair ha hb hc hd cp h,?_,?_⟩
  · have hn : A ≠ 0 := by
      intro he
      obtain ⟨p,q,_,eq,_,_⟩ := relation3 ha hb hc hd h (f:=1) (g:=0) (u:=0) (by simp [he])
      have bad := congrArg (part 0 0) eq
      rw [part_sub,part_neg,part_mul hb,part_mul hc] at bad
      simp [part,bp.ne',cp.ne'] at bad
    intro p hp
    simpa [hn] using hp
  · intro u hu
    obtain ⟨x,y,hy⟩ := Ideal.mem_span_pair.mp hu
    obtain ⟨_,p,q,_,_,hq⟩ := relation3 ha hb hc hd h (f:=-x) (g:=-y) (u:=u)
      (by linear_combination -hy)
    exact Ideal.mem_span_pair.mpr ⟨p,q,by rw [hq]; ring⟩
  · intro v hv
    obtain ⟨x,f,hf,hy⟩ := Ideal.mem_span_insert.mp hv
    obtain ⟨y,z,hy'⟩ := Ideal.mem_span_pair.mp hf
    obtain ⟨_,_,_,i,j,k,_,_,_,he⟩ := relation4 h (f:=-x) (g:=-y) (u:=-z) (v:=v)
      (by linear_combination hy-hy')
    apply Ideal.mem_span_insert.mpr
    exact ⟨i, j*B+k*C, Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩, by rw [he]; ring⟩

end MSW.Bez
