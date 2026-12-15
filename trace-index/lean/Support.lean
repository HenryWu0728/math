import Iso
import Layers
open PowerSeries
namespace TraceIndex.Series
variable {K : Type} [Field K] {S : TraceIndex.Semigroup} {P Q : ℕ → Prop}
    {e v q j i x : ℕ} {f g : PowerSeries K}


theorem support_eq (K : Type) [Field K] :
    (Supp P : PowerSeries K → Prop) = Supp Q ↔ ∀ t, P t ↔ Q t := by
  constructor
  · intro h t
    have e := congrFun h ((X : PowerSeries K)^t)
    exact (supp_X (K:=K)).symm.trans ((iff_of_eq e).trans supp_X)
  intro h
  rw [show P=Q from funext fun t => propext (h t)]

def SumModule (A B : PowerSeries K → Prop) (f : PowerSeries K) :=
  ∃ g h, A g ∧ B h ∧ f=g+h

theorem support_sum :
    SumModule (Supp P) (Supp Q) = (Supp (fun t => P t ∨ Q t) : PowerSeries K → Prop) := by
  classical
  funext f
  apply propext
  constructor
  · rintro ⟨u,w,hu,hw,rfl⟩
    exact supp_add (supp_mono (fun _ => Or.inl) hu) (supp_mono (fun _ => Or.inr) hw)
  intro h
  let u : PowerSeries K := PowerSeries.mk (fun i => if P i then coeff K i f else 0)
  refine ⟨u,f-u,?_,?_,by rw [add_comm,sub_add_cancel]⟩
  · intro t ht
    by_contra hp
    simp [u,coeff_mk,hp] at ht
  · intro t ht
    by_cases hp : P t
    · simp [u,coeff_mk,hp] at ht
    exact (h _ (by simpa [u,coeff_mk,hp] using ht)).resolve_left hp

theorem support_product (hp : ∀ t, S.F<t → P t) (hs : Stable S Q) :
    Product (Supp P) (Supp Q) = (Supp (SumSet P Q) : PowerSeries K → Prop) := by
  funext f
  apply propext
  constructor
  · intro h
    induction h with
    | zero => exact supp_zero
    | term ha hb => exact supp_mul (fun a b ht hu => ⟨a,b,ht,hu,rfl⟩) ha hb
    | add _ _ ih ik => exact supp_add ih ik
  intro hf
  apply decompose (P:=P) (Q:=Q) (n:=2*S.F+2) Product.zero (fun _ _ => Product.add)
    (fun _ h _ k => Product.term (supp_X.mpr h) k)
  intro t ht
  obtain ⟨a,b,ha,hb,et⟩ := hf _ ht
  by_cases h : a<2*S.F+2
  · exact ⟨a,b,h,ha,hb,et⟩
  exact ⟨S.F+1,a-(S.F+1)+b,by omega,hp _ (by omega),
    hs _ _ (S.conductor _ (by omega)) hb,by omega⟩

theorem stableOver (S : TraceIndex.Semigroup) : Stable S (Over S) :=
  fun _ _ hx hy => over_add (over_h hx) hy

theorem stableExtended (S : TraceIndex.Semigroup) : Stable S (Extended S) := by
  intro x y hx hy
  rw [Nat.add_comm]
  exact extended_add hy (over_h hx)

theorem stableRadLayer (S : TraceIndex.Semigroup) (v : ℕ) : Stable S (RadLayer S v) := by
  intro x y hx hy
  rw [Nat.add_comm]
  exact rad_up hy (over_h hx)

theorem highM (S : TraceIndex.Semigroup) : ∀ t, S.F<t → M S t :=
  fun _ h => ⟨S.conductor _ h,by omega⟩

theorem product_ext :
    Product (Supp (M S)) (Supp (Over S)) = (Supp (Extended S) : PowerSeries K → Prop) :=
  support_product (highM S) (stableOver S)

theorem product_deep :
    Product (Supp (M S)) (Supp (Extended S)) = (Supp (Deep S) : PowerSeries K → Prop) := by
  rw [support_product (highM S) (stableExtended S),support_eq]
  exact fun _ => deep_set.symm

theorem principal_iff (he : LeastPos S e) :
    (∃ w : PowerSeries K, ∀ f, Supp (Extended S) f ↔
      ∃ u, Supp (Over S) u ∧ f=u*w) ↔ Principal S e := by
  constructor
  · rintro ⟨w,hw⟩
    have hw' : Supp (Extended S) w := (hw w).mpr
      ⟨1,supp_one.mpr (over_h S.zero),(one_mul w).symm⟩
    obtain ⟨u,_,eu⟩ := (hw (X^e)).mp (supp_X.mpr ⟨e,0,he.1,over_h S.zero,rfl⟩)
    have nz : w≠0 := by
      intro hz
      rw [hz,mul_zero] at eu
      exact pow_ne_zero _ X_ne_zero eu
    obtain ⟨t,⟨m,z,hm,_,et⟩,eo⟩ := order_support hw' nz
    have le := he.2 _ hm
    have trans : ∀ i, M S i → ∃ k, Over S k ∧ i=k+t := by
      intro i hi
      obtain ⟨p,hp,ep⟩ := (hw (X^i)).mp (supp_X.mpr ⟨i,0,hi,over_h S.zero,rfl⟩)
      have pn : p≠0 := by
        intro hz
        rw [hz,zero_mul] at ep
        exact pow_ne_zero _ X_ne_zero ep
      obtain ⟨k,hk,ek⟩ := order_support hp pn
      have eq := congrArg order ep
      rw [order_X_pow,order_mul,ek,eo,← Nat.cast_add,PartENat.natCast_inj] at eq
      exact ⟨k,hk,eq⟩
    obtain ⟨_,_,ee⟩ := trans e he.1
    intro i hi
    obtain ⟨k,hk,ek⟩ := trans i hi
    exact ⟨k,hk,by omega⟩
  intro pr
  refine ⟨X^e,?_⟩
  intro f
  constructor
  · intro hf
    let u : PowerSeries K := PowerSeries.mk (fun t => coeff K (t+e) f)
    have hu : Supp (Over S) u := by
      intro i hi
      obtain ⟨t,ht,et⟩ := principal_ext pr (hf (i+e) (by simpa [u,coeff_mk] using hi))
      rwa [show i=t by omega]
    refine ⟨u,hu,?_⟩
    apply PowerSeries.ext
    intro i
    rw [mul_comm,coeff_X_pow_mul']
    by_cases h : e ≤ i
    · simp [h,u,coeff_mk,Nat.sub_add_cancel h]
    rw [if_neg h]
    by_contra hn
    obtain ⟨_,_,et⟩ := principal_ext pr (hf _ hn)
    omega
  rintro ⟨u,hu,rfl⟩
  exact supp_mul (Q:=fun i => i=e) (fun t _ ht hz => ⟨e,t,he.1,ht,by omega⟩)
    hu (supp_X.mpr rfl)
end TraceIndex.Series
