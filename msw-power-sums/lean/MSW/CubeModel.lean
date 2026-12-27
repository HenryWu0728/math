module

public import MSW.CubeBasic
public import Mathlib.RingTheory.AdjoinRoot

/-! The two local models. They are truncated polynomial algebras in
`t`, with an extra square-zero variable precisely in the single-residue
case. Using an independent variable killed by its first power unifies
the dimension calculation. -/

@[expose] public section
noncomputable section

namespace MSW.Cube
open Polynomial AdjoinRoot

abbrev Base (m : ℕ) := AdjoinRoot (X^m : ℂ[X])
abbrev Model (m n : ℕ) := AdjoinRoot (X^n : (Base m)[X])
def T (m n : ℕ) : Model m n := of (X^n : (Base m)[X]) (root (X^m : ℂ[X]))
def V (m n : ℕ) : Model m n := root (X^n : (Base m)[X])

variable {m n : ℕ}

lemma model_dim (hm : 0 < m) (n : ℕ) : Module.finrank ℂ (Model m n) = m*n := by
  let : Nontrivial (Base m) := AdjoinRoot.nontrivial _ (by rw [degree_X_pow]; exact_mod_cast hm.ne')
  let b := (powerBasis' (monic_X_pow (R:=ℂ) m)).basis
  let c := (powerBasis' (monic_X_pow (R:=Base m) n)).basis
  rw [Module.finrank_eq_card_basis (b.smulTower c),Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin,powerBasis'_dim,powerBasis'_dim,natDegree_X_pow,natDegree_X_pow]

lemma T_rel (m n : ℕ) : T m n ^ m = 0 := by
  have e := eval₂_root (X^m : ℂ[X])
  rw [eval₂_X_pow] at e
  rw [T,←map_pow,e,map_zero]

lemma V_rel (m n : ℕ) : V m n ^ n = 0 := by
  simpa only [V,eval₂_X_pow] using eval₂_root (X^n : (Base m)[X])

lemma T_order (m : ℕ) (hn : 0<n) (k : ℕ) : T m n ^ k = 0 ↔ m ≤ k := by
  refine ⟨fun h => ?_,fun h => pow_eq_zero_of_le h (T_rel m n)⟩
  let g : Model m n →ₐ[ℂ] Base m := liftAlgHom _ (AlgHom.id _ _) 0
    (by rw [eval₂_X_pow,zero_pow hn.ne'])
  have e := congrArg g h
  rw [map_pow,map_zero,T] at e
  unfold g at e
  rw [liftAlgHom_of,AlgHom.id_apply,← mk_X,←map_pow,mk_eq_zero] at e
  simpa only [natDegree_X_pow] using natDegree_le_of_dvd e (pow_ne_zero _ X_ne_zero)

variable {R : Type} [CommRing R] [Algebra ℂ R]

lemma model_lift {t v : R} (ht : t^m=0) (hv : v^n=0) :
    ∃ g : Model m n →ₐ[ℂ] R, g (T m n) = t ∧ g (V m n) = v := by
  let h : Base m →ₐ[ℂ] R := liftAlgHom _ (Algebra.ofId _ _) t (by rw [eval₂_X_pow,ht])
  refine ⟨liftAlgHom _ h v (by rw [eval₂_X_pow,hv]),?_,?_⟩
  · rw [T,liftAlgHom_of]
    unfold h
    rw [liftAlgHom_root]
  · rw [V,liftAlgHom_root]

lemma model_ext {g h : Model m n →ₐ[ℂ] R} (ht : g (T m n) = h (T m n))
    (hv : g (V m n) = h (V m n)) : g=h := by
  apply AdjoinRoot.algHom_ext' _ hv
  apply AdjoinRoot.algHom_ext
  exact ht


local notation "ι" => algebraMap ℂ R

lemma chart_eq {a : ℕ} {w A : ℂ} {u v t : R} :
    Eqn (w^a) ((w^2)^a) u v t a A ↔
    (ι w * (1+u))^a + (ι (w^2) * (1+v))^a + 1 = ι A*t^a := by
  simp only [Eqn,mul_pow,map_pow]

variable {a b c s : ℕ} {A B C w D σ : ℂ} {x y t u : R}

lemma model_equiv (p : Chart a b c A B C w (w^2) x y t) (hw : w≠0)
    (hx : x=ι w*(1+u)) (hy : y=ι (w^2)*(1+ -(ι D*u)))
    (hm : 0<m) (hn : 0<n) (ht : t^m=0) (hu : (u-ι σ*t^s)^n=0)
    (test : ∀ {L : Type} [CommRing L] [Algebra ℂ L] (z t : L),
      t^m=0 → (z-algebraMap ℂ L σ*t^s)^n=0 →
      let v := -(algebraMap ℂ L D*z)
      z^2=0 ∧ Eqn (w^a) ((w^2)^a) z v t a A ∧ Eqn (w^b) ((w^2)^b) z v t b B ∧
        Eqn (w^c) ((w^2)^c) z v t c C) :
    Module.finrank ℂ R = m*n ∧ (∀ k : ℕ, t^k = 0 ↔ m≤k) := by
  let j := algebraMap ℂ (Model m n)
  let z := V m n + j σ * T m n ^ s
  let v := -(j D * z)
  have hz : (z-j σ*T m n^s)^n=0 := by unfold z; rw [add_sub_cancel_right,V_rel]
  obtain ⟨hz2,ea,eb,ec⟩ := test z (T m n) (T_rel m n) hz
  have hv2 : v^2 = 0 := by simp [v,mul_pow,hz2]
  have nx : IsNilpotent (j w*(1+z) - j w) := by
    refine ⟨2,?_⟩
    rw [mul_add,mul_one,add_sub_cancel_left,mul_pow,hz2,mul_zero]
  have ny : IsNilpotent (j (w^2)*(1+v) - j (w^2)) := by
    refine ⟨2,?_⟩
    rw [mul_add,mul_one,add_sub_cancel_left,mul_pow,hv2,mul_zero]
  obtain ⟨F,Fx,Fy,Ft⟩ := p.lift (j w*(1+z)) (j (w^2)*(1+v)) (T m n)
    nx ny ⟨m,T_rel m n⟩ (chart_eq.mp ea) (chart_eq.mp eb) (chart_eq.mp ec)
  obtain ⟨G,Gt,Gv⟩ := model_lift ht hu
  have Fu : F u = z := by
    rw [hx,map_mul,map_add,map_one,AlgHom.commutes] at Fx
    exact add_left_cancel (((isUnit_iff_ne_zero.mpr hw).map j).mul_left_cancel Fx)
  have Gz : G z = u := by
    unfold z j
    rw [map_add,map_mul,map_pow,Gv,Gt,AlgHom.commutes,sub_add_cancel]
  have FG : F.comp G = AlgHom.id ℂ (Model m n) := by
    apply model_ext
    · rw [AlgHom.comp_apply,Gt,Ft,AlgHom.id_apply]
    · rw [AlgHom.comp_apply,Gv,map_sub,map_mul,map_pow,Fu,Ft,AlgHom.commutes,
        AlgHom.id_apply]
      exact add_sub_cancel_right _ _
  have GF : G.comp F = AlgHom.id ℂ R := by
    apply AlgHom.ext_of_adjoin_eq_top p.gen
    rintro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl
    · rw [AlgHom.comp_apply,Fx,AlgHom.id_apply,map_mul,map_add,map_one,Gz,hx]
      unfold j
      rw [AlgHom.commutes]
    · rw [AlgHom.comp_apply,Fy,AlgHom.id_apply,map_mul,map_add,map_one,hy]
      unfold j v
      rw [map_neg,map_mul,Gz,AlgHom.commutes]
      unfold j
      rw [AlgHom.commutes]
    · rw [AlgHom.comp_apply,Ft,Gt,AlgHom.id_apply]
  constructor
  · exact (AlgEquiv.ofAlgHom F G FG GF).toLinearEquiv.finrank_eq.trans (model_dim hm n)
  · intro k
    refine ⟨fun e => ?_,fun h => pow_eq_zero_of_le h ht⟩
    apply (T_order m hn k).mp
    rw [←Ft,←map_pow,e,map_zero]

end MSW.Cube
