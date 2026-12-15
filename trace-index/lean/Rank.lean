import Iso
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
open PowerSeries
namespace TraceIndex.Series
set_option synthInstance.maxHeartbeats 1000000
variable {K : Type} [Field K] {S : TraceIndex.Semigroup}
variable {P Q : ℕ → Prop} {f g : PowerSeries K} {i j n x e q : ℕ}

/-- Generators and coefficients are arbitrary series, not restricted to monomials. -/
def Generates (S : TraceIndex.Semigroup) (P : ℕ → Prop) {n : ℕ}
    (v : Fin n → PowerSeries K) :=
  (∀ i, Supp P (v i)) ∧ ∀ f, Supp P f →
    ∃ c : Fin n → PowerSeries K, (∀ i, Supp S.H (c i)) ∧ f=∑ i, v i*c i

def Mu (S : TraceIndex.Semigroup) (K : Type) [Field K] (P : ℕ → Prop) (n : ℕ) :=
  (∃ v : Fin n → PowerSeries K, Generates S P v) ∧
    ∀ m, ∀ v : Fin m → PowerSeries K, Generates S P v → n ≤ m

def BaseExp (S : TraceIndex.Semigroup) (P : ℕ → Prop) (x : ℕ) :=
  P x ∧ ¬ ∃ y h, P y ∧ M S h ∧ x=y+h

theorem base_covers (S : TraceIndex.Semigroup) (hx : P x) :
    ∃ t h, BaseExp S P t ∧ S.H h ∧ x=t+h := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : ∃ y h, P y ∧ M S h ∧ x=y+h
    · obtain ⟨y,h,hy,hm,he⟩ := hh
      have := hm.2
      obtain ⟨t,k,ht,hk,ey⟩ := ih y (by omega) hy
      exact ⟨_,_,ht,S.add hk hm.1,by omega⟩
    exact ⟨x,0,⟨hx,hh⟩,S.zero,rfl⟩

theorem at_base (hf : Supp P f) (hg : Supp S.H g) (hx : BaseExp S P x) :
    coeff K x (f*g) = coeff K x f * coeff K 0 g := by
  rw [coeff_mul,Finset.sum_eq_single (x,0)]
  · rintro ⟨u,v⟩ huv hne
    have he : u+v=x := Finset.mem_antidiagonal.mp huv
    by_contra hn
    have hp : 0 < v := by
      by_cases hv : v=0
      · exact False.elim (hne (by rw [hv,show u=x by omega]))
      omega
    exact hx.2 ⟨u,v,hf u (left_ne_zero_of_mul hn),⟨hg v (right_ne_zero_of_mul hn),hp⟩,he.symm⟩
  · simp [Finset.mem_antidiagonal]

theorem base_generates (A : List ℕ) (ha : ∀ x, x ∈ A ↔ BaseExp S P x) :
    Generates S P (fun i : Fin A.length => (X : PowerSeries K)^A.get i) := by
  classical
  refine ⟨fun i => supp_X.mpr (((ha _).mp (List.mem_iff_get.mpr ⟨i,rfl⟩)).1),?_⟩
  intro f hf
  let Goal := fun f : PowerSeries K =>
    ∃ c : Fin A.length → PowerSeries K, (∀ i, Supp S.H (c i)) ∧ f=∑ i, X^A.get i*c i
  change Goal f
  apply decompose (P := BaseExp S P) (Q := S.H) (n := A.sum+1)
  · exact ⟨fun _ => 0,fun _ => supp_zero,by simp⟩
  · rintro f g ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨fun i => v i+w i,fun i => supp_add (hv i) (hw i),by simp [mul_add,Finset.sum_add_distrib]⟩
  · intro t ht g hg
    obtain ⟨i,ei⟩ := List.mem_iff_get.mp ((ha t).mpr ht)
    refine ⟨fun k => if k=i then g else 0,?_,?_⟩
    · intro k
      dsimp only
      split
      · exact hg
      exact supp_zero
    rw [← ei]
    simp [mul_ite]
  intro i hi
  obtain ⟨t,h,ht,hh,he⟩ := base_covers S (hf i hi)
  have ht' : t ≤ A.sum := by
    have h := (ha _).mpr ht
    clear ha
    suffices ∀ l : List ℕ, t ∈ l → t ≤ l.sum from this A h
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.mem_cons,List.sum_cons]
      rintro (rfl|h')
      · omega
      have := ih h'; omega
  exact ⟨t,h,Nat.lt_succ_of_le ht',ht,hh,he⟩

theorem rank_lower {m : ℕ} (A : List ℕ) (hn : A.Nodup)
    (ha : ∀ x, x ∈ A ↔ BaseExp S P x) (v : Fin m → PowerSeries K)
    (hv : Generates S P v) : A.length ≤ m := by
  classical
  have hb : ∀ i, BaseExp S P (A.get i) :=
    fun i => (ha _).mp (List.mem_iff_get.mpr ⟨i,rfl⟩)
  have reps := fun i => hv.2 _ (supp_X.mpr (hb i).1)
  choose c hc he using reps
  let C := fun i k => coeff K 0 (c i k)
  let V := fun k j => coeff K (A.get j) (v k)
  have dot : ∀ i j, ∑ k, V k j*C i k = if j=i then 1 else 0 := by
    intro i j
    have eq := congrArg (coeff K (A.get j)) (he i)
    rw [map_sum,coeff_X_pow] at eq
    simp only [(List.nodup_iff_injective_get.mp hn).eq_iff] at eq
    rw [eq]
    exact Finset.sum_congr rfl (fun k _ => (at_base (hv.1 k) (hc i k) (hb j)).symm)
  let ϕ : (Fin A.length → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun w k => ∑ i, C i k*w i
      map_add' := by intro x y; funext k; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intro t x; funext k; simp [Finset.mul_sum,mul_left_comm] }
  have inv : ∀ w j, ∑ k, V k j * ϕ w k = w j := by
    intro w j
    change ∑ k, V k j * (∑ i, C i k*w i) = w j
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,dot]
    simp [ite_mul]
  have inj : Function.Injective ϕ := by
    intro x y heq
    funext i
    rw [← inv x i,← inv y i,heq]
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

theorem mu_of_count (K : Type) [Field K] (h : Count (BaseExp S P) n) : Mu S K P n := by
  obtain ⟨A,hn,rfl,ha⟩ := h
  exact ⟨⟨_,base_generates A ha⟩,fun _ => rank_lower A hn ha⟩


theorem mu_unique (h : Mu S K P i) (k : Mu S K P j) : i=j := by
  obtain ⟨v,hv⟩ := h.1
  obtain ⟨w,hw⟩ := k.1
  exact Nat.le_antisymm (h.2 _ w hw) (k.2 _ v hv)

theorem atom_mu {A : List ℕ} (K : Type) [Field K] (ha : Atoms S A) :
    Mu S K (M S) A.length := by
  apply mu_of_count
  refine ⟨A,ha.1,rfl,?_⟩
  intro x
  rw [ha.2]
  constructor
  · rintro ⟨hx,hh⟩
    exact ⟨hx,fun ⟨u,v,hu,hv,he⟩ => hh u v hu hv he⟩
  rintro ⟨hx,hh⟩
  exact ⟨hx,fun u v hu hv he => hh ⟨u,v,hu,hv,he⟩⟩

/-- Theorem 1.1 for the normalized monomial canonical module.
The coefficients and the module isomorphisms are unrestricted. -/
theorem theorem_1_1 (idx : TraceIndexAt S K q) (hq : 2 ≤ q)
    (hv : Mu S K (M S) (q+2)) (he : LeastPos S e) :
    ∃ r, Count (B S) r ∧ Mu S K (Power S 1) r ∧ (r=2 ∨ r=3) ∧
      (r=3 ↔ Iso S K q) ∧ (Iso S K q ↔ ShiftEq S K q e) ∧
      ∀ j, 1 ≤ j → j ≤ q → Mu S K (Power S j) (j+r-1) := by
  obtain ⟨A,ha⟩ := atoms_exist S
  have eq := mu_unique (atom_mu K ha) hv
  obtain ⟨r,hr,ht,hiso,heq,hpow⟩ := ring_main idx hq ha eq he
  have powers : ∀ j, 1 ≤ j → j ≤ q → Mu S K (Power S j) (j+r-1) :=
    fun j lo hi => mu_of_count K (hpow j lo hi)
  have first := powers 1 (by omega) (by omega)
  rw [show 1+r-1=r by omega] at first
  exact ⟨r,hr,first,ht,hiso,heq,powers⟩

end TraceIndex.Series
