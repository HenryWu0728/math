module

public import MSW.Chart
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A rectangle of monomials at a coordinate point

The exact binomials with unit coefficients send the exponent of y around
a circle of length a+b by steps of a.  The walk can stop only on the
rectangle i < b, j < a.  A complete circuit forces the monomial to vanish.
-/
noncomputable section
namespace MSW.Coord

variable {R : Type} [CommRing R] {a b : ℕ} {y t U V : R}

structure Binomial (a b : ℕ) (y t U V : R) : Prop where
  pa : 0 < a
  pab : a < b
  ea : y^a = U * t^a
  eb : y^b = V * t^b
  u : IsUnit U
  v : IsUnit V
  disc : IsUnit (U^(b/a.gcd b) - V^(a/a.gcd b))

private theorem walk (h : Binomial a b y t U V) (i j k : ℕ) (hi : i < a+b) :
    ∃ r s p q : ℕ, r < a+b ∧ r+s=i+j ∧
      r + (a+b)*q = i + a*(p+q) ∧
      U^p*(y^i*t^j) = V^q*(y^r*t^s) ∧ (p+q=k ∨ (r<b ∧ s<a)) := by
  induction k with
  | zero => exact ⟨i,j,0,0,hi,rfl,by simp,by simp,Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨r,s,p,q,hr,hrs,he,hm,hend⟩ := ih
    by_cases stop : r<b ∧ s<a
    · exact ⟨r,s,p,q,hr,hrs,he,hm,Or.inr stop⟩
    obtain hk := hend.resolve_right stop
    by_cases hb : b ≤ r
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
      refine ⟨d,s+b,p,q+1,by omega,by omega,?_,?_,Or.inl (by omega)⟩
      · rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc p, Nat.mul_add a (p+q),Nat.mul_one]
        omega
      · rw [hm,pow_add y, h.eb, pow_succ, pow_add t]
        ring
    · have hs : a ≤ s := by omega
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
      refine ⟨r+a,d,p+1,q,by omega,by omega,?_,?_,Or.inl (by omega)⟩
      · rw [show p+1+q=p+q+1 by omega,Nat.mul_add a (p+q),Nat.mul_one]
        omega
      · rw [pow_add y,h.ea,pow_succ,pow_add t] at *
        linear_combination U*hm

theorem Binomial.reduce (h : Binomial a b y t U V) (i j : ℕ) (hne : y^i*t^j ≠ 0) :
    ∃ r s : ℕ, r < b ∧ s < a ∧ r+s=i+j ∧ (∃ u, y^i*t^j = u*(y^r*t^s)) ∧ (a.gcd b ∣ i → a.gcd b ∣ r) := by
  have ha := h.pa
  have hb := h.pab
  obtain ⟨r,s,p,q,hr,hrs,he,hm,hend⟩ :=
    walk h (i%b) (j+b*(i/b)) (b/a.gcd b + a/a.gcd b)
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))
  have hi := Nat.mod_add_div i b
  have hi' : y^i*t^j = V^(i/b)*(y^(i%b)*t^(j+b*(i/b))) := by
    conv => lhs; rw [← hi, pow_add, pow_mul, h.eb, mul_pow]
    rw [pow_add t, pow_mul]
    ring
  have stop : r < b ∧ s < a := by
    rcases hend with hloop|done
    · have dg := Nat.gcd_dvd_left a b
      have dg' := Nat.gcd_dvd_right a b
      have hl : a*(b/a.gcd b + a/a.gcd b) = (a+b)*(a/a.gcd b) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_div_assoc _ dg' |>.symm,
          Nat.mul_div_assoc b dg |>.symm,Nat.mul_comm a b,Nat.add_comm]
      rw [hloop,hl] at he
      have e : r = i%b := by
        apply Nat.ModEq.eq_of_lt_of_lt _ hr (by have := Nat.mod_lt i (show 0<b by omega); omega)
        change r%(a+b)=i%b%(a+b)
        simpa only [Nat.add_mul_mod_self_left] using congrArg (· % (a+b)) he
      rw [e] at he
      have eq : q=a/a.gcd b := Nat.mul_left_cancel (by omega) (Nat.add_left_cancel he)
      have ep : p=b/a.gcd b := by omega
      rw [e,show s=j+b*(i/b) by omega,eq,ep] at hm
      have hz := h.disc.mul_right_eq_zero.mp (by rw [sub_mul,hm,sub_self])
      exact (hne (by rw [hi',hz,mul_zero])).elim
    · exact done
  refine ⟨r,s,stop.1,stop.2,by omega,?_,fun hd => by
    have l := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd l q)).mpr
    rw [he]
    exact Nat.dvd_add ((Nat.dvd_mod_iff (Nat.gcd_dvd_right a b)).mpr hd)
      (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a b) _)⟩
  obtain ⟨d,hd⟩ := (h.u.pow p).exists_right_inv
  refine ⟨V^(i/b)*(d*V^q),?_⟩
  rw [hi',mul_assoc (V^(i/b)),mul_assoc d,← hm,← mul_assoc d,mul_comm d,hd,one_mul]

theorem Binomial.kill (h : Binomial a b y t U V) : t^(a+b-a.gcd b) = 0 := by
  by_contra he
  obtain ⟨r,s,hr,hs,e,-,d⟩ := h.reduce 0 (a+b-a.gcd b) (by simpa)
  have dv := Nat.dvd_sub (Nat.gcd_dvd_right a b) (d (dvd_zero _))
  have := Nat.le_of_dvd (show 0 < b-r by omega) dv
  omega

private theorem reach (h : 0<a) (h' : a<b) :
    ∃ k, a*k ≡ b-a.gcd b [MOD a+b] := by
  let g := a.gcd b
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ h
  have ga : g ∣ a := Nat.gcd_dvd_left _ _
  have gb : g ∣ b := Nat.gcd_dvd_right _ _
  have gm : g ∣ a+b := dvd_add ga gb
  have gc : Nat.Coprime (a/g) ((a+b)/g) := by
    have p := Nat.coprime_div_gcd_div_gcd (m:=a) (n:=a+b) (Nat.gcd_pos_of_pos_left _ h)
    rwa [Nat.gcd_self_add_right] at p
  have hg := Nat.le_of_dvd h ga
  have hh : 1 < (a+b)/g := by
    have e := Nat.div_mul_cancel gm
    by_contra! h₁
    have := Nat.mul_le_mul_right g h₁
    rw [one_mul, e] at this
    omega
  obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime gc hh
  have hmod : (a/g)*m ≡ 1 [MOD (a+b)/g] := by
    change _ % _ = 1 % _
    rwa [Nat.mod_eq_of_lt hh]
  obtain ⟨l,hl⟩ := Nat.dvd_sub gb (dvd_refl g)
  refine ⟨m*l,?_⟩
  have hm' := (hmod.mul_left' g).mul_right l
  rw [← Nat.mul_assoc,Nat.mul_div_cancel' ga, Nat.mul_div_cancel' gm,
    Nat.mul_one, Nat.mul_assoc, ← hl] at hm'
  exact hm'

theorem Binomial.index (h : Binomial a b y t U V)
    (hrect : ∀ r s : ℕ, r < b → s < a → y^r*t^s ≠ 0) (k : ℕ) :
    t^k = 0 ↔ a+b-a.gcd b ≤ k := by
  refine ⟨fun hz => ?_,fun hk => pow_eq_zero_of_le hk h.kill⟩
  have ha := h.pa
  have hb := h.pab
  by_contra! hlt
  have hzero := pow_eq_zero_of_le (show k ≤ a+b-a.gcd b-1 by omega) hz
  obtain ⟨m,hmod⟩ := reach ha hb
  obtain ⟨r,s,p,q,hr,hrs,he,hm,hend⟩ := walk h 0 (a+b-a.gcd b-1) m (by omega)
  rw [hzero, mul_zero,mul_zero] at hm
  have stop : r < b ∧ s < a := by
    rcases hend with e|done
    · rw [e,zero_add] at he
      have e' : r = b-a.gcd b := by
        apply Nat.ModEq.eq_of_lt_of_lt _ hr (by omega)
        change r%(a+b) = (b-a.gcd b)%(a+b)
        rw [← Nat.add_mul_mod_self_left r (a+b) q, he]
        exact hmod
      have := Nat.gcd_pos_of_pos_left b ha
      have := Nat.le_of_dvd (show 0 < b by omega) (Nat.gcd_dvd_right a b)
      omega
    · exact done
  exact hrect r s stop.1 stop.2 ((h.v.pow q).mul_right_eq_zero.mp hm.symm)

end MSW.Coord
