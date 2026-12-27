module
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
@[expose] public section

noncomputable section
namespace MSW.Bez
open MvPolynomial

/-!
A short Koszul argument in four variables. Exactness modulo an ideal
is lifted across a regular element whose power kills the homology.
This avoids requiring any Cohen--Macaulay machinery.
-/

variable {R : Type*} [CommRing R] {n m l k : ℕ}

abbrev Vec (n : ℕ) (R : Type*) := Fin n → R
abbrev Mat (n m : ℕ) (R : Type*) [CommRing R] := Vec n R →ₗ[R] Vec m R

def Mod (I : Ideal R) (u : Vec n R) : Prop := ∀ i, u i ∈ I

lemma Mod.sub {I : Ideal R} {u v : Vec n R} (hu : Mod I u) (hv : Mod I v) :
    Mod I (u-v) := fun i ↦ I.sub_mem (hu i) (hv i)

lemma Mod.map {I : Ideal R} {u : Vec n R} (hu : Mod I u) (d : Mat n m R) : Mod I (d u) := by
  classical
  have r : u = ∑ i, u i • (Pi.single i 1 : Vec n R) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [r, map_sum]
  intro i
  rw [Finset.sum_apply]
  refine I.sum_mem fun j _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact I.mul_mem_right _ (hu j)

def Exact (I : Ideal R) (d : Mat n m R) (e : Mat l n R) : Prop :=
  ∀ u, Mod I (d u) → ∃ v, Mod I (e v - u)

lemma Mod.lift {I : Ideal R} {x : R} {u : Vec n R}
    (h : Mod (Ideal.span {x} ⊔ I) u) : ∃ v, Mod I (u - x • v) := by
  have hi (i : Fin n) : ∃ v : R, u i - x * v ∈ I := by
    obtain ⟨r, hr, s, hs, e⟩ := Submodule.mem_sup.mp (h i)
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hr
    exact ⟨v, by rw [← e, add_sub_cancel_left]; exact hs⟩
  choose v hv using hi
  exact ⟨v,hv⟩

lemma exact_lift {I : Ideal R} {x : R} {d : Mat n m R} {e : Mat l n R} {g : Mat k l R}
    (reg : ∀ p, x*p ∈ I → p ∈ I)
    (zero : ∀ w, e (g w)=0)
    (higher : Exact (Ideal.span {x} ⊔ I) e g)
    (torsion : ∀ u, Mod I (d u) → ∃ N : ℕ, ∃ v, Mod I (e v - x^N • u)) :
    Exact I d e := by
  intro u hu
  obtain ⟨N, hN⟩ := torsion u hu
  induction N with
  | zero => simpa using hN
  | succ N ih =>
    apply ih
    obtain ⟨v,hv⟩ := hN
    rw [pow_succ', mul_smul] at hv
    have ev : Mod (Ideal.span {x} ⊔ I) (e v) := by
      intro i
      refine Submodule.mem_sup.mpr ⟨x*((x^N • u) i),Ideal.mem_span_singleton.mpr ⟨_,rfl⟩,
        _, hv i,?_⟩
      simp
    obtain ⟨w,hw⟩ := higher v ev
    obtain ⟨t,ht⟩ := hw.lift
    have hex := ht.map e
    rw [map_sub,map_sub,zero,map_smul,zero_sub] at hex
    refine ⟨-t, fun i ↦ reg _ ?_⟩
    have eq : x * ((e (-t) - x^N • u) i) =
        ((-(e v) - x • e t) - -(e v - x • (x^N • u))) i := by
      simp only [map_neg, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [eq]
    exact I.sub_mem (hex i) (I.neg_mem (hv i))

/-- The exterior multiplication homotopy implies the torsion condition in `exact_lift`. -/
lemma kill {I : Ideal R} {d : Mat n m R} {e : Mat l n R} (u : Vec n R)
    (hu : Mod I (d u)) (x : R) (h : Mat n l R) (g : Mat m n R)
    (eq : e (h u) + g (d u) = x • u) : ∃ v, Mod I (e v - x • u) := by
  refine ⟨h u,?_⟩
  rw [←eq, sub_add_cancel_left]
  exact fun i ↦ I.neg_mem ((hu.map g) i)


def d1 (A B C D : R) : Mat 4 1 R where
  toFun v := ![A * v 0 + B * v 1 + C * v 2 + D * v 3]
  map_add' u v := by ext i; fin_cases i; simp; ring
  map_smul' r v := by ext i; fin_cases i; simp; ring

def w1 (A B C D : R) : Mat 1 4 R where
  toFun v := ![A * v 0,
    B * v 0,
    C * v 0,
    D * v 0]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

def d2 (A B C D : R) : Mat 6 4 R where
  toFun v := ![-B * v 0 - C * v 1 - D * v 2,
    A * v 0 - C * v 3 - D * v 4,
    A * v 1 + B * v 3 - D * v 5,
    A * v 2 + B * v 4 + C * v 5]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

def w2 (A B C D : R) : Mat 4 6 R where
  toFun v := ![-B * v 0 + A * v 1,
    -C * v 0 + A * v 2,
    -D * v 0 + A * v 3,
    -C * v 1 + B * v 2,
    -D * v 1 + B * v 3,
    -D * v 2 + C * v 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

def d3 (A B C D : R) : Mat 4 6 R where
  toFun v := ![C * v 0 + D * v 1,
    -B * v 0 + D * v 2,
    -B * v 1 - C * v 2,
    A * v 0 + D * v 3,
    A * v 1 - C * v 3,
    A * v 2 + B * v 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

def w3 (A B C D : R) : Mat 6 4 R where
  toFun v := ![C * v 0 - B * v 1 + A * v 3,
    D * v 0 - B * v 2 + A * v 4,
    D * v 1 - C * v 2 + A * v 5,
    D * v 3 - C * v 4 + B * v 5]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

def d4 (A B C D : R) : Mat 1 4 R where
  toFun v := ![-D * v 0,
    C * v 0,
    -B * v 0,
    A * v 0]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

def w4 (A B C D : R) : Mat 4 1 R where
  toFun v := ![-D * v 0 + C * v 1 - B * v 2 + A * v 3]
  map_add' u v := by ext i; fin_cases i; simp; ring
  map_smul' r v := by ext i; fin_cases i; simp; ring

variable (A B C D P Q S T : R)

lemma d1_sq (u : Vec 6 R) : d1 A B C D (d2 A B C D u) = 0 := by
  ext j; fin_cases j; simp [d1, d2]; ring

lemma d2_sq (u : Vec 4 R) : d2 A B C D (d3 A B C D u) = 0 := by
  ext j; fin_cases j <;> simp [d2, d3] <;> ring

lemma d3_sq (u : Vec 1 R) : d3 A B C D (d4 A B C D u) = 0 := by
  ext j; fin_cases j <;> simp [d3, d4] <;> ring

lemma homotopy1 (u : Vec 4 R) :
    d2 A B C D (w2 P Q S T u) + w1 P Q S T (d1 A B C D u) =
    (P*A + Q*B + S*C + T*D) • u := by
  ext j; fin_cases j <;> simp [d1, w1, d2, w2] <;> ring

lemma homotopy2 (u : Vec 6 R) :
    d3 A B C D (w3 P Q S T u) + w2 P Q S T (d2 A B C D u) =
    (P*A + Q*B + S*C + T*D) • u := by
  ext j; fin_cases j <;> simp [d2, w2, d3, w3] <;> ring

lemma homotopy3 (u : Vec 4 R) :
    d4 A B C D (w4 P Q S T u) + w3 P Q S T (d3 A B C D u) =
    (P*A + Q*B + S*C + T*D) • u := by
  ext j; fin_cases j <;> simp [d3, w3, d4, w4] <;> ring

lemma homotopy4 (u : Vec 1 R) :
    w4 P Q S T (d4 A B C D u) =
    (P*A + Q*B + S*C + T*D) • u := by
  ext j; fin_cases j; simp [d4, w4]; ring


lemma koszul (x y z t : R)
    (regx : ∀ p, x*p ∈ (⊥ : Ideal R) → p ∈ (⊥ : Ideal R))
    (regy : ∀ p, y*p ∈ Ideal.span {x} → p ∈ Ideal.span {x})
    (regz : ∀ p, z*p ∈ Ideal.span {y,x} → p ∈ Ideal.span {y,x})
    (regt : ∀ p, t*p ∈ Ideal.span {z,y,x} → p ∈ Ideal.span {z,y,x})
    (powers : ∀ u ∈ ({x,y,z,t} : Set R), ∃ n : ℕ, u^n ∈ Ideal.span {A,B,C,D}) :
    Exact ⊥ (d1 A B C D) (d2 A B C D) := by
  have coeffs (u) (hu : u ∈ ({x,y,z,t} : Set R)) :
      ∃ (n : ℕ) (p q s t : R), u^n = p*A + q*B + s*C + t*D := by
    obtain ⟨n,hn⟩ := powers u hu
    obtain ⟨p,f,hf,eq⟩ := Ideal.mem_span_insert.mp hn
    obtain ⟨q,g,hg,eq'⟩ := Ideal.mem_span_insert.mp hf
    obtain ⟨s,t,eq''⟩ := Ideal.mem_span_pair.mp hg
    exact ⟨n,p,q,s,t,by rw [eq,eq',←eq'']; ring⟩
  have e4 : Exact (Ideal.span {z,y,x}) (d4 A B C D) (0 : Mat 1 1 R) := by
    intro u hu
    obtain ⟨n,p,q,s,r,eq⟩ := coeffs t (by simp)
    have ht := hu.map (w4 p q s r)
    rw [homotopy4, ←eq] at ht
    refine ⟨0, fun i ↦ ?_⟩
    have hi : t^n * u i ∈ Ideal.span {z,y,x} := ht i
    simp only [LinearMap.zero_apply, Pi.sub_apply, Pi.zero_apply, zero_sub]
    apply Submodule.neg_mem
    clear eq ht
    induction n with
    | zero => simpa using hi
    | succ n ih => apply ih; apply regt; rwa [pow_succ', mul_assoc] at hi
  have e3 : Exact (Ideal.span {y,x}) (d3 A B C D) (d4 A B C D) := by
    rw [Ideal.span_insert] at e4
    refine exact_lift regz (fun w ↦ by simp) e4 ?_
    intro u hu
    obtain ⟨n,p,q,s,r,eq⟩ := coeffs z (by simp)
    exact ⟨n, kill u hu _ (w4 p q s r) (w3 p q s r) (by rw [eq,homotopy3])⟩
  have e2 : Exact (Ideal.span {x}) (d2 A B C D) (d3 A B C D) := by
    rw [Ideal.span_insert] at e3
    refine exact_lift regy (d3_sq A B C D) e3 ?_
    intro u hu
    obtain ⟨n,p,q,s,r,eq⟩ := coeffs y (by simp)
    exact ⟨n, kill u hu _ (w3 p q s r) (w2 p q s r) (by rw [eq,homotopy2])⟩
  refine exact_lift (g:=d3 A B C D) regx (d2_sq A B C D) (by simpa using e2) ?_
  intro u hu
  obtain ⟨n,p,q,s,r,eq⟩ := coeffs x (by simp)
  exact ⟨n, kill u hu _ (w2 p q s r) (w1 p q s r) (by rw [eq,homotopy1])⟩

abbrev P4 := MvPolynomial (Fin 4) ℂ
def Regular (I : Ideal P4) (x : P4) : Prop := ∀ p, x*p ∈ I → p ∈ I

lemma regular_var {i : Fin 4} {s : Set (Fin 4)} (h : i ∉ s) :
    Regular (Ideal.span (X '' s)) (X i) := by
  have hp := span_X_image_isPrime (R:=ℂ) s
  have hh : Ideal.span (X '' s) ≤ RingHom.ker (eval (Pi.single i (1:ℂ))) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have hn : j ≠ i := by rintro rfl; contradiction
    simp [hn]
  intro p he
  refine (hp.mem_or_mem he).resolve_left ?_
  intro hi
  have eq := RingHom.mem_ker.mp (hh hi)
  simp at eq

lemma regular_vars :
    Regular ⊥ (X 0) ∧ Regular (Ideal.span {X 0}) (X 1) ∧
    Regular (Ideal.span {X 1,X 0}) (X 2) ∧ Regular (Ideal.span {X 2,X 1,X 0}) (X 3) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using (regular_var (s:=∅) (i:=0) (by simp))
  · simpa using (regular_var (s:={0}) (i:=1) (by decide))
  · simpa using (regular_var (s:={1,0}) (i:=2) (by decide))
  · simpa using (regular_var (s:={2,1,0}) (i:=3) (by decide))

def Isolated (A B C D : P4) : Prop :=
  ∀ v : Fin 4 → ℂ, eval v A = 0 → eval v B = 0 → eval v C = 0 → eval v D = 0 → v = 0

theorem koszul_four {A B C D : P4} (zero : Isolated A B C D) :
    Exact ⊥ (d1 A B C D) (d2 A B C D) := by
  obtain ⟨h1,h2,h3,h4⟩ := regular_vars
  apply koszul A B C D _ _ _ _ h1 h2 h3 h4
  have aux (i : Fin 4) : ∃ n : ℕ, X i ^ n ∈ Ideal.span {A,B,C,D} := by
    change X i ∈ (Ideal.span {A,B,C,D}).radical
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ), mem_vanishingIdeal_iff]
    intro v hv
    simp only [zeroLocus_span, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, aeval_eq_eval] at hv
    rw [aeval_X,zero v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2]
    rfl
  rintro _ (rfl|rfl|rfl|h)
  · exact aux _
  · exact aux _
  · exact aux _
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact aux _

end MSW.Bez
