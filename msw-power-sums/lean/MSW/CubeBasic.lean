module

public import MSW.Chart
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! At a cube-root point, with the notation of Section 7, write
`U = A u + B v` where `A, B` are the two roots raised to the repeated
residue class. We use `U, u` as local coordinates. -/

@[expose] public section
noncomputable section

namespace MSW.Cube

structure Roots (A B : ℂ) : Prop where
  sum : A + B + 1 = 0
  mul : A * B = 1
  sq : A ^ 2 = B
  sq' : B ^ 2 = A
  ne : B ≠ 1

variable {A B w : ℂ}

lemma roots (h : w ^ 3 = 1) (hw : w ≠ 1) : Roots w (w^2) := by
  have h2 : w^2*w = 1 := by linear_combination h
  refine ⟨?_,by linear_combination h,rfl,by linear_combination w*h,?_⟩
  · apply (mul_eq_zero.mp (show (w - 1) * (w + w ^ 2 + 1) = 0 by linear_combination h)).resolve_left
    exact sub_ne_zero.mpr hw
  · intro e
    rw [e,one_mul] at h2
    exact hw h2

lemma Roots.swap (r : Roots A B) : Roots B A := by
  refine ⟨by linear_combination r.sum, by linear_combination r.mul,r.sq',r.sq,?_⟩
  intro h
  apply r.ne
  rw [← r.sq,h,one_pow]

lemma Roots.nonzero (r : Roots A B) : B ≠ 0 := by
  intro h
  have he := r.mul
  simp [h] at he

lemma Roots.diff_sq (r : Roots A B) : (B-1)^2 = -3*B := by
  linear_combination r.sq' + r.sum

lemma pow_three (hw : w^3 = 1) (n : ℕ) : w^n = w^(n%3) := by
  conv => lhs; rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hw, one_pow, mul_one]

variable {R : Type} [CommRing R] [Algebra ℂ R]

local notation "ι" => algebraMap ℂ R

def q (n : ℕ) : ℂ := ((n:ℂ)-1)/2

lemma taylor (n : ℕ) (u : R) :
    ∃ P : R, (1+u)^n = 1 + ι n*u + (ι (n*q n) + P*u)*u^2 := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih
    have he : (↑(n+1) : ℂ) * q (n+1) = n*q n+n := by simp only [q,Nat.cast_add,Nat.cast_one]; ring
    refine ⟨ι (n*q n) + P*(1+u),?_⟩
    rw [pow_succ,hP,he,Nat.cast_succ,map_add,map_add,map_one]
    ring

lemma taylor_sq {u : R} (hu : u^2 = 0) (n : ℕ) : (1+u)^n = 1 + ι n*u := by
  obtain ⟨P,h⟩ := taylor n u
  rw [h,hu,mul_zero,add_zero]

lemma normalized {n : ℕ} (hn : 0<n) (u : R) :
    ∃ P : R, ι ((n:ℂ)⁻¹)*((1+u)^n-1) = u + (ι (q n) + P*u)*u^2 := by
  obtain ⟨P,hP⟩ := taylor n u
  have h : ι ((n:ℂ)⁻¹) * ι n = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one]
  refine ⟨ι ((n:ℂ)⁻¹) * P, ?_⟩
  rw [hP,map_mul]
  linear_combination (u+ι (q n)*u^2)*h

def Eqn (A B : ℂ) (u v t : R) (n : ℕ) (D : ℂ) : Prop :=
  ι A*(1+u)^n + ι B*(1+v)^n + 1 = ι D * t^n

lemma Eqn.normal {u v t : R} {n : ℕ} {D : ℂ} (eq : Eqn A B u v t n D)
    (r : Roots A B) (hn : 0<n) :
    ∃ P Q : R,
      ι A * u + ι B * v + ι A * (ι (q n) + P*u)*u^2 + ι B * (ι (q n) + Q*v)*v^2 =
      ι (D / n) * t^n := by
  obtain ⟨P,hP⟩ := normalized hn u
  obtain ⟨Q,hQ⟩ := normalized hn v
  have hs : ι A + ι B + 1 = 0 := by rw [← map_add, ← map_one ι, ← map_add, r.sum, map_zero]
  refine ⟨P,Q,?_⟩
  unfold Eqn at eq
  rw [div_eq_mul_inv,map_mul]
  linear_combination ι ((n:ℂ)⁻¹) * (eq - hs) - ι A * hP - ι B * hQ

lemma Eqn.linear {u v t : R} {n : ℕ} {D : ℂ} (r : Roots A B) (hn : 0<n)
    (hu : u^2 = 0) (hv : v^2 = 0) :
    Eqn A B u v t n D ↔ ι A * u + ι B * v = ι (D / n) * t^n := by
  constructor
  · intro h
    obtain ⟨P,Q,e⟩ := h.normal r hn
    simpa [hu,hv] using e
  · intro h
    have hs : ι A + ι B + 1 = 0 := by rw [← map_add, ← map_one ι, ← map_add, r.sum, map_zero]
    have hnD : ι n * ι (D/n) = ι D := by
      rw [← map_mul, mul_div_cancel₀ D (Nat.cast_ne_zero.mpr hn.ne')]
    unfold Eqn
    rw [taylor_sq hu,taylor_sq hv]
    linear_combination ι n*h + hs + t^n*hnD


variable {u v U t : R} {n : ℕ} {D : ℂ}

structure Repeated (f : R →ₐ[ℂ] ℂ) (B : ℂ) (U u t : R) (n : ℕ) (D : ℂ) : Prop where
  repr : ∃ E F : R, f E = 1 ∧ f F = -B*q n ∧
    E * U + F * u^2 = ι (D/n)*t^n

structure Single (f : R →ₐ[ℂ] ℂ) (B : ℂ) (U u t : R) (n : ℕ) (D : ℂ) : Prop where
  repr : ∃ G H : R, f H = B-1 ∧ G * U + H * u = ι (D/n)*t^n

lemma express (r : Roots A B) (hU : U = ι A * u + ι B * v) : v = ι A * U - ι B * u := by
  have hm : ι A * ι B = 1 := by rw [← map_mul,r.mul,map_one]
  have hs : ι A ^2 = ι B := by rw [← map_pow,r.sq]
  rw [hU]
  linear_combination -v*hm - u*hs

lemma line_same (r : Roots A B) (e : v = -(ι B * u)) : ι A * u + ι B * v = 0 := by
  have hs : ι B ^ 2 = ι A := by rw [← map_pow,r.sq']
  rw [e]
  linear_combination -u*hs

lemma line_other (r : Roots A B) (e : v = -(ι B * u)) : ι B * u + ι A * v = ι (B-1) * u := by
  have hm : ι A * ι B = 1 := by rw [← map_mul,r.mul,map_one]
  rw [e,map_sub,map_one]
  linear_combination -u*hm

variable {f : R →ₐ[ℂ] ℂ}

lemma Eqn.repeated (eq : Eqn A B u v t n D) (r : Roots A B) (hn : 0<n)
    (hu : f u = 0) (hv : f v = 0) (hU : U = ι A * u + ι B * v) :
    Repeated f B U u t n D := by
  obtain ⟨P,Q,eq'⟩ := eq.normal r hn
  let Z := ι B * (ι (q n) + Q*v)
  have ev : v^2 = ι A*(v-ι B*u)*U + ι B^2*u^2 := by
    linear_combination (v-ι B*u)*express r hU
  refine ⟨1 + Z*ι A*(v-ι B*u),ι A*(ι (q n) + P*u) + Z*ι B^2,?_,?_,?_⟩
  · simp [hu,hv]
  · have hB : B^3=1 := by rw [pow_succ,r.sq',r.mul]
    simp only [Z,map_mul,map_add,map_pow,AlgHom.commutes,hv,hu,mul_zero,add_zero]
    linear_combination q n * (hB + r.sum)
  · unfold Z
    linear_combination eq' + hU - ι B * (ι (q n) + Q*v) * ev

lemma Eqn.single (eq : Eqn B A u v t n D) (r : Roots A B) (hn : 0<n)
    (hu : f u = 0) (hv : f v = 0) (hU : U = ι A * u + ι B * v) :
    Single f B U u t n D := by
  obtain ⟨P,Q,eq'⟩ := eq.normal r.swap hn
  let Z := ι A + ι A * (ι (q n) + Q*v)*v
  refine ⟨Z*ι A,ι B + ι B*(ι (q n) + P*u)*u - Z*ι B,?_,?_⟩
  · simp only [Z,map_mul,map_add,map_sub,AlgHom.commutes,hv,hu,mul_zero,add_zero]
    linear_combination -r.mul
  · unfold Z
    linear_combination eq' - (ι A + ι A * (ι (q n) + Q*v)*v) * express r hU

end MSW.Cube
