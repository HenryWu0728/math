import Rescaled
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}

set_option synthInstance.maxHeartbeats 1000000
variable {d : ℕ}

def UExp (S : TraceIndex.Semigroup) (d j x : ℕ) :=
  ∃ k t, k≤j ∧ S.H t ∧ x=k*d+t

theorem stableU (S : TraceIndex.Semigroup) (d j : ℕ) : Stable S (UExp S d j) := by
  rintro x y hx ⟨k,t,hk,ht,eq⟩
  exact ⟨_,_,hk,S.add hx ht,by omega⟩

theorem U_is_power (K : Type) [Field K] (S : TraceIndex.Semigroup) (d i j : ℕ) :
    Product (Supp (UExp S d i)) (Supp (UExp S d j)) =
      (Supp (UExp S d (i+j)) : PowerSeries K → Prop) := by
  have high : ∀ t, S.F<t → UExp S d i t :=
    fun t h => ⟨0,t,Nat.zero_le _,S.conductor _ h,by simp⟩
  rw [support_product high (stableU S d j),support_eq]
  intro t
  constructor
  · rintro ⟨u,v,⟨k,r,hk,hr,eu⟩,⟨l,s,hl,hs,ev⟩,eq⟩
    exact ⟨k+l,r+s,by omega,S.add hr hs,by rw [Nat.add_mul]; omega⟩
  rintro ⟨k,r,hk,hr,eq⟩
  have e : min i k*d+(k-min i k)*d=k*d := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  exact ⟨min i k*d+r,(k-min i k)*d,⟨_,_,by exact Nat.min_le_left _ _,hr,rfl⟩,
    ⟨k-min i k,0,by omega,S.zero,rfl⟩,by omega⟩

def EndM (S : TraceIndex.Semigroup) (f : PowerSeries K) :=
  ∀ g, Supp (M S) g → Supp (M S) (g*f)

theorem E_support : (EndM S : PowerSeries K → Prop)=Supp (Preserves S) := by
  funext f
  apply propext
  constructor
  · intro h i hi m hm
    exact h _ (supp_X.mpr hm) (m+i) (by
      rw [coeff_X_pow_mul',if_pos (by omega : m≤m+i),Nat.add_sub_cancel_left]
      exact hi)
  exact fun hf _ hg => supp_mul (fun _ _ hm hp => hp _ hm) hg hf

theorem preserved_product (sm : Simple S d)
    (high : ∀ t, S.F<t → P t) (keep : ∀ x y, P x → Preserves S y → P (x+y)) :
    Product (Supp P) (Actual S K j) = Product (Supp P) (Supp (UExp S d j)) := by
  rw [actual_iff,support_product high (stablePow S j),
    support_product high (stableU S d j),support_eq]
  intro t
  constructor
  · rintro ⟨u,v,hu,⟨z,r,hz,hr,ev⟩,et⟩
    obtain ⟨k,l,hk,hl,ez⟩ := simple_sum sm hz
    exact ⟨_,k*d+r,keep _ _ hu hl,⟨_,_,hk,hr,rfl⟩,by omega⟩
  rintro ⟨u,v,hu,⟨k,r,hk,hr,ev⟩,et⟩
  exact ⟨u,v,hu,⟨_,_,pad (repeatStep sm.1 k) hk,hr,ev⟩,et⟩

def UColon (S : TraceIndex.Semigroup) (d j : ℕ) (f : PowerSeries K) :=
  ∀ g, Supp (UExp S d j) g → Supp S.H (f*g)

theorem colon_U (sm : Simple S d) (hj : 1≤j) :
    (UColon S d j : PowerSeries K → Prop)=Colon S j := by
  rw [colon_eq]
  funext f
  apply propext
  constructor
  · intro h t ht
    have hh : ∀ k, k≤j → S.H (t+k*d) := by
      intro k hk
      have hu : UExp S d j (k*d) := ⟨k,0,hk,S.zero,rfl⟩
      apply h _ (supp_X.mpr hu)
      rw [mul_comm f,coeff_X_pow_mul',if_pos (by omega : k*d≤t+k*d),Nat.add_sub_cancel]
      exact ht
    have pos : 0<t := by
      by_cases hz : t=0
      · have hd := hh 1 hj
        rw [hz,Nat.zero_add,Nat.one_mul] at hd
        exact False.elim (step_gap S sm.1 sm.2.1 hd)
      omega
    exact (run_iff sm hj).mpr (fun k hk => ⟨hh k hk,by omega⟩)
  intro hf g hg
  rw [mul_comm]
  apply colon_iff.mpr hf
  refine supp_mono ?_ hg
  rintro _ ⟨k,r,hk,hr,ev⟩
  exact ⟨_,_,pad (repeatStep sm.1 k) hk,hr,ev⟩

inductive UTrace (S : TraceIndex.Semigroup) (K : Type) [Field K] (d j : ℕ) :
    PowerSeries K → Prop
  | zero : UTrace S K d j 0
  | image (φ : moduleOf K (stableU S d j) →ₗ[ringOf S K] moduleOf K (stableH S))
      (f : moduleOf K (stableU S d j)) : UTrace S K d j (φ f).val
  | add {f g} : UTrace S K d j f → UTrace S K d j g → UTrace S K d j (f+g)

theorem Utrace_product :
    UTrace S K d j = Product (UColon S d j) (Supp (UExp S d j)) := by
  funext f
  apply propext
  constructor
  · intro h
    induction h with
    | zero => exact .zero
    | add _ _ ih ik => exact .add ih ik
    | image φ u =>
      have hz : UExp S d j 0 := ⟨0,0,Nat.zero_le _,S.zero,by simp⟩
      let one : moduleOf K (stableU S d j) := ⟨1,supp_one.mpr hz⟩
      have eq : ∀ v, (φ v).val=v.val*(φ one).val :=
        mul_by_map (stableU S d j) (stableH S) hz φ
      rw [eq u,mul_comm]
      refine .term ?_ u.property
      intro g hg
      rw [mul_comm]
      have h := eq ⟨g,hg⟩
      change (φ ⟨g,hg⟩).val=g*(φ one).val at h
      rw [← h]; exact (φ _).property
  intro h
  induction h with
  | zero => exact .zero
  | add _ _ ih ik => exact .add ih ik
  | @term f g hf hg =>
    rw [mul_comm]
    exact UTrace.image (multMap (stableU S d j) (stableH S) f
      (fun u hu => by rw [mul_comm]; exact hf _ hu)) ⟨g,hg⟩

theorem lemma_4_1 (K : Type) [Field K] (sm : Simple S d) (hj : 1≤j) :
    Product (EndM S) (Actual S K 1) = Product (EndM S) (Supp (UExp S d 1)) ∧
    (Colon S j : PowerSeries K → Prop)=UColon S d j ∧
    Trace S K j=UTrace S K d j ∧
    Product (Supp (M S)) (Actual S K j)=Product (Supp (M S)) (Supp (UExp S d j)) := by
  have keep : ∀ x y, M S x → Preserves S y → M S (x+y) := fun _ _ hx hy => hy _ hx
  have high : ∀ t, S.F<t → I S j t :=
    fun _ ht => ⟨S.conductor _ ht,fun _ _ => S.conductor _ (by omega)⟩
  refine ⟨?_,(colon_U sm hj).symm,?_,preserved_product sm (highM S) keep⟩
  · rw [E_support]
    apply preserved_product sm
    · intro t ht m _
      exact highM S _ (by omega)
    intro x y hx hy t ht
    rw [← Nat.add_assoc]; exact hy _ (hx _ ht)
  have ih : ∀ x y, I S j x → Preserves S y → I S j (x+y) := by
    intro x y hx hy
    apply (run_iff sm hj).mpr
    intro k hk
    rw [Nat.add_right_comm]
    exact hy _ ((run_iff sm hj).mp hx k hk)
  rw [Utrace_product,colon_U sm hj,colon_eq,← preserved_product sm high ih]
  have prod := stage_product (S:=S) (K:=K) (q:=j) (i:=j)
  rw [colon_eq] at prod
  rw [prod]
  exact funext fun _ => propext trace_iff
end TraceIndex.Series
