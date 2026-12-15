import Coordinates
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}

variable {R : ℕ → Prop}

/-- Extend by zero on exponents absent from the source, then shift. -/
noncomputable def shiftCoords (P Q : ℕ → Prop) (e : ℕ) : Space K P →ₗ[K] Space K Q := by
  classical
  exact {
    toFun := fun u y => if h : e≤y.val ∧ P (y.val-e) then u ⟨_,h.2⟩ else 0
    map_add' := by
      intro u w
      funext y
      simp only [Pi.add_apply]
      split <;> simp
    map_smul' := by
      intro c u
      funext y
      simp only [Pi.smul_apply,RingHom.id_apply]
      split <;> simp }

theorem shift_at (u : Space K P) (hx : P x) (hy : Q (e+x)) :
    shiftCoords P Q e u ⟨e+x,hy⟩ = u ⟨x,hx⟩ := by
  classical
  simp [shiftCoords,hx]

theorem zero_off (u : Space K P) (y : {t // Q t}) (hn : ¬P y.val) :
    shiftCoords P Q 0 u y=0 := by
  classical
  simp [shiftCoords,hn]

theorem same_at (u : Space K P) (y : {t // Q t}) (hy : P y.val) :
    shiftCoords P Q 0 u y=u ⟨_,hy⟩ := by
  classical
  simp [shiftCoords,hy]

theorem shift_exact (K : Type) [Field K] (sub : ∀ t, R t → P t)
    (eq : ∀ y, Q y ↔ ∃ x, P x ∧ ¬R x ∧ y=e+x) :
    Function.Injective (shiftCoords (K:=K) R P 0) ∧
    LinearMap.range (shiftCoords (K:=K) R P 0) = LinearMap.ker (shiftCoords P Q e) ∧
    Function.Surjective (shiftCoords (K:=K) P Q e) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro u v h
    funext x
    have hh := congrFun h ⟨_,sub _ x.property⟩
    rw [same_at u (⟨_,sub _ x.property⟩ : {t // P t}) x.property,same_at v (⟨_,sub _ x.property⟩ : {t // P t}) x.property] at hh
    exact hh
  · ext u
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    constructor
    · rintro ⟨v,rfl⟩
      funext y
      obtain ⟨t,ht⟩ := y
      obtain ⟨x,hx,hn,rfl⟩ := (eq _).mp ht
      rw [shift_at _ hx]
      exact zero_off v _ hn
    intro hh
    refine ⟨fun t => u ⟨_,sub _ t.property⟩,?_⟩
    funext t
    by_cases h : R t.val
    · rw [same_at _ t h]
    rw [zero_off _ t h]
    have ht := (eq _).mpr ⟨_,t.property,h,rfl⟩
    have hz := congrFun hh ⟨_,ht⟩
    rw [shift_at _ t.property] at hz
    exact hz.symm
  intro v
  let u : Space K P := fun x => if h : Q (e+x.val) then v ⟨_,h⟩ else 0
  refine ⟨u,?_⟩
  funext y
  obtain ⟨t,ht⟩ := y
  obtain ⟨x,hx,_,rfl⟩ := (eq _).mp ht
  rw [shift_at _ hx]
  simp [u,ht]

/-- The maps in the degreewise short exact sequence of Corollary 6.2. -/
theorem corollary_6_2_exact (K : Type) [Field K] (h : Classified3 S q)
    (hq : 2≤q) (he : LeastPos S e) (hi : 1≤i) :
    let incl := shiftCoords (K:=K) (TorsionExp S i) (Minimal S i) 0
    let φ := shiftCoords (K:=K) (Minimal S i) (BasisAt S q i) e
    Function.Injective incl ∧ LinearMap.range incl = LinearMap.ker φ ∧
      Function.Surjective φ :=
  shift_exact K (fun _ h => h.1) (fun _ => basis_exact hq h he hi)

theorem induced_by_monomial (h : Classified3 S q) (hq : 2≤q) (he : LeastPos S e)
    (hi : 1≤i) (hf : Actual S K i f) :
    TraceNumerator S K q i (X^e*f) ∧
    shiftCoords (Minimal S i) (BasisAt S q i) e (project (Minimal S i) f) =
      project (BasisAt S q i) (X^e*f) := by
  constructor
  · have start := least_start he h.2.1 (by omega)
    have hc : Colon S q ((X : PowerSeries K)^e) := by rw [colon_eq]; exact supp_X.mpr start
    exact ⟨_,0,Product.term hc hf,Product.zero,(add_zero _).symm⟩
  funext y
  obtain ⟨t,ht⟩ := y
  obtain ⟨x,hx,_,rfl⟩ := (basis_exact hq h he hi).mp ht
  rw [shift_at _ hx]
  change coeff K x f=coeff K (e+x) (X^e*f)
  rw [coeff_X_pow_mul',if_pos (by omega : e≤e+x),Nat.add_sub_cancel_left]

theorem trace_dimension {a b d w u : ℕ} (K : Type) [Field K]
    (law : TraceLaw S q a b d w u) (i : ℕ) :
    Module.finrank K (Space K (BasisAt S q i))=min (i+1) w+u :=
  coordinate_dim K (law.dim _)

theorem boundary_dimension {G : List ℕ} {f d : ℕ} (K : Type) [Field K]
    (E : Edge S q e f d) (hg : Atoms S G) (i : ℕ) :
    Module.finrank K (Space K (BasisAt S q i))=G.length-q+min i (q+2) :=
  coordinate_dim K (E.stage_count hg _)

theorem torsion_dimension {t : ℕ} (K : Type) [Field K]
    (law : TorsionLaw S t) (i : ℕ) :
    Module.finrank K (Space K (TorsionExp S i))=if 1≤i ∧ i≤t then 1 else 0 :=
  coordinate_dim K (law _)

end TraceIndex.Series
