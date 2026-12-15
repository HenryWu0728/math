import FiberRing
namespace TraceIndex
namespace Cone
variable {S : TraceIndex.Semigroup} {K : Type} [Field K] {s : Shape}
  {q a d b : ℕ} {m n k : Mon}
open PowerSeries Series
variable {i j v : ℕ} {f g : PowerSeries (PowerSeries K)}


noncomputable def generator (S : TraceIndex.Semigroup) (K : Type) [Field K] : rees S K :=
  ⟨X,⟨1+1,by intro i hi; rw [coeff_X,if_neg (by omega)]⟩,by
    intro i
    rw [coeff_X]
    split
    · exact supp_one.mpr (power_zero S i)
    exact supp_zero⟩

noncomputable def fiberX (S : TraceIndex.Semigroup) (K : Type) [Field K] : FiberCone S K :=
  Ideal.Quotient.mk (fiberIdeal S K) (generator S K)

noncomputable def basisSeries (K : Type) [Field K] (h : Power S i v) : rees S K :=
  ⟨C (PowerSeries K) (X^v)*X^i,⟨i+1,by
    intro j hj; rw [coeff_C_mul_X_pow,if_neg (by omega)]⟩,by
      intro j
      rw [coeff_C_mul_X_pow]
      split
      · next eq => subst j; exact supp_X.mpr h
      exact supp_zero⟩

theorem nonzero_class (K : Type) [Field K] (h : Minimal S i v) :
    Ideal.Quotient.mk (fiberIdeal S K) (basisSeries K h.1)≠0 := by
  intro hz
  have eq := (quotient_zero _).mp hz i v h
  change coeff K v (coeff (PowerSeries K) i (C (PowerSeries K) (X^v)*X^i))=0 at eq
  rw [coeff_C_mul_X_pow,if_pos rfl,coeff_X_pow,if_pos rfl] at eq
  exact one_ne_zero eq

theorem killed_class (K : Type) [Field K] (hv : Power S i v) (hj : i≤j)
    (hn : ¬ Minimal S j v) :
    fiberX S K^(j-i) * Ideal.Quotient.mk (fiberIdeal S K) (basisSeries K hv)=0 := by
  rw [fiberX,← map_pow,← map_mul,quotient_zero]
  intro t x hx
  change coeff K x (coeff (PowerSeries K) t
    (X^(j-i)*(C (PowerSeries K) (X^v)*X^i)))=0
  rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hj,coeff_C_mul_X_pow]
  split
  · next eq =>
      subst t
      rw [coeff_X_pow,if_neg (show x≠v by rintro rfl; exact hn hx)]
  rw [map_zero]

theorem X_regular_iff (S : TraceIndex.Semigroup) (K : Type) [Field K] :
    Function.Injective (fun p : FiberCone S K => fiberX S K*p) ↔
    ∀ i v, ¬ TorsionExp S i v := by
  constructor
  · rintro inj i v ⟨hm,j,hj,hn⟩
    have cancel : ∀ n (u : FiberCone S K), fiberX S K^n*u=0 → u=0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro u hu
        rw [pow_succ',mul_assoc] at hu
        exact ih u (inj (hu.trans (mul_zero _).symm))
    exact nonzero_class K hm (cancel _ _ (killed_class K hm.1 hj hn))
  intro free f g e
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← sub_eq_zero,← map_sub,quotient_zero]
  change fiberX S K * _ = fiberX S K * _ at e
  rw [← sub_eq_zero,← mul_sub,← map_sub,fiberX,← map_mul,quotient_zero] at e
  intro i v hv
  have h : Minimal S (i+1) v := Classical.byContradiction
    (fun hn => free _ _ ⟨hv,i+1,by omega,hn⟩)
  have eq := e _ _ h
  change coeff K v (coeff (PowerSeries K) (i+1) (X*(u-w).val))=0 at eq
  rwa [mul_comm,coeff_succ_mul_X] at eq

theorem X_boundary {f : ℕ} (K : Type) [Field K] (E : Edge S q a f d) :
    Function.Injective (fun p : FiberCone S K => fiberX S K*p) := by
  rw [X_regular_iff]
  intro i v
  cases i with
  | zero => exact torsion_zero
  | succ i => exact edge_free E (by omega)

theorem X_criterion (K : Type) [Field K] (M : TorsionLaw S v) :
    Function.Injective (fun p : FiberCone S K => fiberX S K*p) ↔ v=0 :=
  (X_regular_iff S K).trans M.free

theorem X_of_poly (h : Steps S s) :
    fiberMap (K:=K) h (term (1,0,0) (1:K)) = (fiberX S K : FiberCone S K) := by
  classical
  change Ideal.Quotient.mk (fiberIdeal S K) (gradedMap (K:=K) h (term (1,0,0) (1:K))) = Ideal.Quotient.mk (fiberIdeal S K) (generator S K)
  refine congrArg (Ideal.Quotient.mk (fiberIdeal S K)) ?_
  apply Subtype.ext
  change substitute s (term (1,0,0) (1:K))=X
  rw [substitute_term]
  simp [monImage,key,Active]

end Cone
end TraceIndex
