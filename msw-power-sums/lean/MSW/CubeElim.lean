module

public import MSW.CubeBasic

/-! Eliminate the linear coordinate and read off the exact nilpotence
relations. The possible tie between the orders d and 2s requires the
generic coefficient condition. -/

@[expose] public section
noncomputable section

namespace MSW.Cube

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {f : R →ₐ[ℂ] ℂ} {u v U t : R}
  {A B w D E S : ℂ} {a b c d e s : ℕ}

local notation "ι" => algebraMap ℂ R

lemma kill (h : ∀ z, f z ≠ 0 → IsUnit z) {P x : R} (hP : f P ≠ 0) (he : P * x = 0) :
    x = 0 := by
  apply (h P hP).mul_left_cancel
  rwa [mul_zero]

lemma lower (h : ∀ z, f z ≠ 0 → IsUnit z) (ft : f t = 0) {P Q : R} (hP : f P ≠ 0)
    (hd : d<e) (he : P*t^d = Q*t^e) : t^d = 0 := by
  apply kill h (P:=P-Q*t^(e-d))
  · rw [map_sub,map_mul,map_pow,ft,zero_pow (by omega : e-d≠0),mul_zero,sub_zero]
    exact hP
  · rw [sub_mul,mul_assoc,←pow_add,Nat.sub_add_cancel hd.le,he,sub_self]

lemma compare (h : ∀ z, f z ≠ 0 → IsUnit z) (ft : f t = 0) {P Q : R}
    (hP : d ≤ e → f P ≠ 0) (hQ : f Q ≠ 0) (htie : d=e → f Q ≠ f P)
    (he : P*t^d = Q*t^e) : t^(min d e) = 0 := by
  rcases lt_trichotomy d e with hl|rfl|hl
  · rw [min_eq_left hl.le]
    exact lower h ft (hP hl.le) hl he
  · rw [min_self]
    apply kill h (P:=Q-P)
    · rw [map_sub]
      exact sub_ne_zero.mpr (htie rfl)
    · rw [sub_mul,he,sub_self]
  · rw [min_eq_right hl.le]
    exact lower h ft hQ hl he.symm

lemma reduced (p : Repeated f B U u t d D) (p' : Repeated f B U u t e E)
    (de : d<e) (ft : f t = 0) :
    ∃ K M : R, f K = -B*((d:ℂ)-e)/2 ∧ f M = D/d ∧ K*u^2 = M*t^d := by
  obtain ⟨G,H,hG,hH,he⟩ := p.repr
  obtain ⟨I,J,hI,hJ,he'⟩ := p'.repr
  refine ⟨I*H-G*J,I*ι (D/d)-G*ι (E/e)*t^(e-d),?_,?_,?_⟩
  · rw [map_sub,map_mul,map_mul,hG,hH,hI,hJ]
    unfold q
    ring
  · simp [hG,hI,ft,show e-d ≠ 0 by omega]
  · rw [sub_mul _ (_ * t^(e-d)) _,mul_assoc _ (t^(e-d)),←pow_add,Nat.sub_add_cancel de.le]
    linear_combination I*he - G*he'

lemma det_ne (r : Roots A B) (de : d<e) : -B*((d:ℂ)-e)/2 ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr r.nonzero)
    (sub_ne_zero.mpr (by exact_mod_cast de.ne))) (by norm_num)

lemma clearU (h : ∀ z, f z ≠ 0 → IsUnit z) (p : Repeated f B U u t d D)
    (hu : u^2 = 0) (ht : t^d=0) : U=0 := by
  obtain ⟨G,H,hG,_,he⟩ := p.repr
  apply kill h (P:=G)
  · simp [hG]
  · simpa [hu,ht] using he

lemma one_residue (r : Roots A B) (h : ∀ z, f z ≠ 0 → IsUnit z) (ft : f t = 0)
    (pa : Repeated f B U u t a D) (pb : Repeated f B U u t b E) (pc : Repeated f B U u t c S)
    (ha : 0<a) (ab : a<b) (bc : b<c) (hD : D≠0) : t^a=0 ∧ u^2=0 ∧ U=0 := by
  obtain ⟨K,M,hK,hM,eq⟩ := reduced pa pb ab ft
  obtain ⟨L,N,hL,_,eq'⟩ := reduced pb pc bc ft
  have ht : t^a=0 := by
    apply lower h ft (P:=L*M) (Q:=K*N) _ ab
    · linear_combination K*eq' - L*eq
    rw [map_mul,hL,hM]
    exact mul_ne_zero (det_ne r bc) (div_ne_zero hD (Nat.cast_ne_zero.mpr ha.ne'))
  have hu : u^2=0 := by
    apply kill h (P:=K)
    · rw [hK]
      exact det_ne r ab
    · rw [eq,ht,mul_zero]
  exact ⟨ht,hu,clearU h pa hu ht⟩

lemma solve_u (r : Roots A B) (h : ∀ z, f z ≠ 0 → IsUnit z) (hu : f u = 0)
    (p : Repeated f B U u t e E) (p' : Single f B U u t s S) :
    ∃ M N : R, f M = (S/s)/(B-1) ∧ u = M*t^s + N*t^e := by
  obtain ⟨G,H,hG,_,he⟩ := p.repr
  obtain ⟨I,J,hJ,he'⟩ := p'.repr
  let Z := G*J-I*H*u
  have hZ : f Z = B-1 := by simp [Z,hG,hJ,hu]
  obtain ⟨V,hV⟩ := (h Z (hZ ▸ sub_ne_zero.mpr r.ne)).exists_left_inv
  refine ⟨V*G*ι (S/s),-V*I*ι (E/e),?_,?_⟩
  · have hV' := congrArg f hV
    rw [map_mul,hZ,map_one] at hV'
    rw [map_mul,map_mul,hG,AlgHom.commutes]
    change f V * 1 * (S/s) = (S/s)/(B-1)
    apply (eq_div_iff (sub_ne_zero.mpr r.ne)).mpr
    linear_combination S/s*hV'
  · unfold Z at hV
    linear_combination V*G*he' - V*I*he - u*hV

lemma coeff (r : Roots A B) :
    -B*((d:ℂ)-e)/2 * ((S/s)/(B-1))^2 = ((d:ℂ)-e)/6 * (S/s)^2 := by
  rw [div_pow,mul_div_assoc',div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr r.ne)),r.diff_sq]
  ring

lemma different (r : Roots A B) (h : ∀ z, f z ≠ 0 → IsUnit z)
    (ft : f t = 0) (hu : f u = 0)
    (pd : Repeated f B U u t d D) (pe : Repeated f B U u t e E)
    (ps : Single f B U u t s S) (hd : 0<d) (hs : 0<s) (de : d<e)
    (hD : D≠0) (hS : 2*s≤d → S≠0) (hg : 2*s=d → D / d ≠ ((d:ℂ)-e)/6 * (S/s)^2) :
    t^(min d (2*s))=0 ∧ u^2=0 ∧ U=0 := by
  obtain ⟨K,L,hK,hL,eq⟩ := reduced pd pe de ft
  obtain ⟨M,N,hM,eu⟩ := solve_u r h hu pe ps
  let P := K * M^2
  let Q := L - K*N*(2*M*t^s + N*t^e)*t^(e-d)
  have hP : f P = ((d:ℂ)-e)/6 * (S/s)^2 := by
    unfold P
    rw [map_mul,map_pow,hK,hM,coeff r]
  have hQ : f Q = D/d := by simp [Q,hL,ft,show e-d≠0 by omega]
  have ht : t^(min d (2*s)) = 0 := by
    rw [min_comm]
    apply compare h ft (P:=P) (Q:=Q)
    · intro hle
      rw [hP]
      have hn : (d:ℂ) ≠ e := by exact_mod_cast de.ne
      exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hn) (by norm_num))
        (pow_ne_zero _ (div_ne_zero (hS hle) (Nat.cast_ne_zero.mpr hs.ne')))
    · rw [hQ]
      exact div_ne_zero hD (Nat.cast_ne_zero.mpr hd.ne')
    · rw [hP,hQ]
      exact hg
    · unfold P Q
      rw [sub_mul,mul_assoc _ (t^(e-d)),←pow_add,Nat.sub_add_cancel de.le,
        mul_comm 2 s,pow_mul]
      rw [eu] at eq
      linear_combination eq
  have td : t^d=0 := pow_eq_zero_of_le (min_le_left _ _) ht
  have hu' : u^2=0 := by
    apply kill h (P:=K)
    · rw [hK]
      exact det_ne r de
    · rw [eq,td,mul_zero]
  exact ⟨ht,hu',clearU h pd hu' td⟩

end MSW.Cube
