import Rees
namespace TraceIndex
namespace Cone
variable {S : TraceIndex.Semigroup} {K : Type} [Field K] {s : Shape}
  {q a d b : ℕ} {m n k : Mon}
open PowerSeries Series
variable {i j v : ℕ} {f g : PowerSeries (PowerSeries K)}


def Active (s : Shape) (m : Mon) := s.kind=Kind.binary → m.2.2=0

theorem key_plus (s : Shape) (m n : Mon) :
    key s (plus m n)=((key s m).1+(key s n).1,(key s m).2+(key s n).2) := by
  simp only [key,plus,Prod.mk.injEq,Nat.add_mul]
  omega

theorem active_plus : Active s (plus m n) ↔ Active s m ∧ Active s n := by
  simp only [Active,plus]
  exact ⟨fun h => ⟨fun hk => by have := h hk; omega,fun hk => by have := h hk; omega⟩,
    fun h hk => by rw [h.1 hk,h.2 hk]⟩

theorem power_repeat (h : Power S 1 v) (n : ℕ) : Power S n (n*v) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact power_zero _ _
  | succ n ih => rw [Nat.succ_mul]; exact power_product ih h

structure Steps (S : TraceIndex.Semigroup) (s : Shape) : Prop where
  y : Power S 1 s.d
  z : s.kind≠Kind.binary → Power S 1 s.c

theorem realize_steps (M : Model S s) (H : ByRow q a d b s)
    (hq : 2≤q) (h : Family S q a d b) : Steps S s := by
  constructor
  · have eq : s.d=d := by cases H <;> rfl
    rw [eq]
    exact power_of_sum (.cons (sufficiency hq h).simple.1 .nil)
  intro ne
  have live : Live s 0 0 1 := by
    cases H <;> simp [Live,Normal,binary,moving,fixed] at ne ⊢
    split <;> omega
  simpa using ((M.criterion _ _ _).mpr live).2.1

theorem active_power (h : Steps S s) (hm : Active s m) :
    Power S (key s m).1 (key s m).2 := by
  obtain ⟨x,y,z⟩ := m
  have hz : Power S z (z*s.c) := by
    by_cases he : s.kind=Kind.binary
    · have ze : z=0 := hm he
      rw [ze,Nat.zero_mul]; exact power_zero _ _
    exact power_repeat (h.z he) _
  exact power_mono (show y+z≤x+y+z by omega) (power_product (power_repeat h.y y) hz)

noncomputable def monImage (s : Shape) (m : Mon) (c : K) :
    PowerSeries (PowerSeries K) := by
  classical
  exact if Active s m then C (PowerSeries K) (C K c * X^(key s m).2) * X^(key s m).1 else 0

theorem image_product (s : Shape) (m n : Mon) (c t : K) :
    monImage s (plus m n) (c*t) = monImage s m c * monImage s n t := by
  classical
  by_cases hm : Active s m <;> by_cases hn : Active s n <;>
    simp only [monImage,active_plus,hm,hn,not_true_eq_false,and_true,and_false,
      false_and,if_true,if_false,zero_mul,mul_zero]
  rw [key_plus]
  simp only [map_mul,pow_add]
  rw [mul_mul_mul_comm (C (PowerSeries K) (C K c)) (C (PowerSeries K) (C K t)),
    mul_mul_mul_comm]

noncomputable def substitute (s : Shape) : Poly K →+ PowerSeries (PowerSeries K) :=
  Finsupp.liftAddHom (fun m => {
    toFun := monImage s m
    map_zero' := by
      classical
      simp [monImage]
    map_add' := by
      classical
      intro a b
      by_cases hm : Active s m <;> simp [monImage,hm,add_mul] })

theorem substitute_term (s : Shape) (m : Mon) (c : K) :
    substitute s (term m c) = monImage s m c := by
  unfold substitute term
  change Finsupp.liftAddHom _ (Finsupp.single m c)=_
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem substitute_prod (s : Shape) (p r : Poly K) :
    substitute s (p*r)=substitute s p*substitute s r := by
  induction p using poly_induction with
  | h0 => simp
  | ha f g hf hg => rw [add_mul,map_add,hf,hg,map_add,add_mul]
  | hs m c =>
    induction r using poly_induction with
    | h0 => simp
    | ha f g hf hg => rw [mul_add,map_add,hf,hg,map_add,mul_add]
    | hs n t => rw [term_mul,substitute_term,substitute_term,substitute_term,image_product]

theorem substitute_one (s : Shape) :
    substitute s (1 : Poly K)=1 := by
  classical
  change substitute s (term (0,0,0) (1:K))=1
  rw [substitute_term]
  simp [monImage,Active,key]

theorem substitute_mem (h : Steps S s) (p : Poly K) : substitute s p ∈ rees S K := by
  classical
  induction p using poly_induction with
  | h0 => rw [map_zero]; exact (rees S K).zero_mem
  | ha f g hf hg => rw [map_add]; exact (rees S K).add_mem hf hg
  | hs m c =>
    rw [substitute_term,monImage]
    split
    · next hm =>
        refine ⟨⟨(key s m).1+1,?_⟩,?_⟩
        · intro i hi; rw [coeff_C_mul_X_pow,if_neg (by omega)]
        intro i
        rw [coeff_C_mul_X_pow]
        split
        · next e =>
            subst i
            intro t ht
            rw [coeff_C_mul_X_pow] at ht
            by_cases eq : t=(key s m).2
            · rw [eq]; exact active_power h hm
            exact False.elim (ht (if_neg eq))
        exact supp_zero
    exact (rees S K).zero_mem

noncomputable def gradedMap (h : Steps S s) : Poly K →+* rees S K where
  toFun p := ⟨_,substitute_mem h p⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (substitute_one s)
  map_add' p r := Subtype.ext (map_add _ p r)
  map_mul' p r := Subtype.ext (substitute_prod _ p r)

noncomputable def fiberMap (h : Steps S s) : Poly K →+* FiberCone S K :=
  (Ideal.Quotient.mk (fiberIdeal S K)).comp (gradedMap h)

end Cone
end TraceIndex
