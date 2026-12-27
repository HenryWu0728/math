module

public import MSW.ZCycloLow

/-!
The local conditions for uniqueness of a lift are collected in `Shape`.
The additional leading congruence in `Aligned` permits comparison up to a cyclic
permutation of the three projective coordinates.
-/

@[expose] public section

noncomputable section
namespace MSW.Place.ZCyclo
open scoped MSW.Signed
open Cyclo Lift Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2]
variable {x X u z Z U V : R} {m n d : ℤ} {s t : ℕ}

structure Shape (D : Place R k) (x y : R) (m n : ℤ) (t : ℕ) : Prop where
  om : Odd m
  cx : D.rd x^3=1
  cy : D.rd y^3=1
  zm : ZS x y m = 0
  zn : ZS x y n = 0
  tp : 0<t
  et : D.Ex (x^m-D.lf (D.rd x^m)) t
  kind :
    (3*t = D.e ∧ D.rd x^n = D.rd x^m ∧ ∃ h : ℤ, Odd h ∧ n=m+4*h) ∨
    (3*t = D.e ∧ ∃ d : ℤ, Odd d ∧ n=2*d ∧ D.rd x^d = D.rd x^m) ∨
    (3*t = 2*D.e ∧ D.rd x^n ≠ D.rd x^m ∧ 4 ∣ n ∧ n≠0)

structure Aligned (D : Place R k) (x y : R) (m n : ℤ) (t l : ℕ) : Prop where
  shape : Shape D x y m n t
  edge : 3*t=l*D.e
  lead : D.Lo ((x^m-D.lf (D.rd x^m))^3-2^l) (3*t+1)

theorem odd_four (om : Odd m) (ru : D.rd u = 1) (hs : D.Lo (u^m-1) s)
    (om' : Odd d) (et : D.e = 3*t) (st : t ≤ s) :
    D.Lo (u^(4*d)-1-(u^m-1)^4) (s+4*t+(if t=s then 0 else 1)) := by
  have ep := D.ep
  have l := principal_pow D ru om hs om'
  have r : D.Lo (u^d-1) s := by
    simpa using (l.down (show s ≤ min (D.e+s) (2*s) by omega)).add hs
  rw [four]
  by_cases e : t=s
  · rw [ite_eq_left e]
    have h := fourth_err l hs (by omega)
    by_cases ht : s=0
    · rw [ht] at e
      simp only [e,ht,Nat.zero_add,Nat.mul_zero]
      exact D.low _
    exact (fourth r).sclose h (by omega) (by omega)
  · rw [ite_eq_right e]
    exact (fourth r).sclose (fourth_err l hs (by omega)) (by omega) (by omega)

theorem fourth_exact (om : Odd m) (ru : D.rd u = 1) (hs : D.Lo (u^m-1) t)
    (om' : Odd d) (et : D.e = 3*t) (pt : 0<t) :
    D.Lo (u^(4*d)-1-(u^m-1)^4) (4*t+1) := by
  exact (odd_four om ru hs om' et le_rfl).down (by omega)

theorem even_two (om : Odd m) (ru : D.rd u=1) (hs : D.Lo (u^m-1) s)
    (od : Odd d) (et : 3*t=D.e) (st : t<s)
    (vu : D.Lo (V-U^2) (2*t)) :
    D.Lo (V*(u^(2*d)-1) - (2*V*(u^m-1)+(U*(u^m-1))^2)) (D.e+s+1) := by
  have ep := D.ep
  have l := principal_pow D ru om hs od
  have a := (D.at_two.lo.mul l).left V
  have b := (square_err l hs).left V
  have c := vu.mul (hs.pow 2)
  rw [twice]
  refine (((a.down ?_).add (b.down ?_)).add (c.down ?_)).as_eq (by ring) <;> omega

variable (D)

theorem teich_pow (om : Odd m) (hx : D.rd X ≠ 0)
    (et : D.Lo (X^m-D.lf (D.rd X^m)) t) (j : ℤ) :
    D.Lo (X^j-D.lf (D.rd X^j)) t := by
  obtain ⟨z,hz,hX⟩ := parameter D hx
  have e (h : ℤ) : X^h-D.lf (D.rd X^h) = D.lf (D.rd X^h)*((1+z)^h-1) := by
    rw [D.lf_zp,mul_sub,←zp_mul,←hX,mul_one]
  rw [e] at et ⊢
  have un := (D.un _).mp (show D.rd (D.lf (D.rd X^m)) ≠ 0 by rw [D.rd_lf];exact zpow_ne_zero _ hx)
  have h : D.Lo ((1+z)^m-1) t := un.dvd_mul_left.mp et
  have lo := (pow_close D (show D.rd (1+z) = 1 by simp [hz]) om h).1
  rw [add_sub_cancel_left] at lo
  obtain ⟨a,eq⟩ := D.zfirst hz j
  apply Lo.left
  exact (lo.right ((j:R)+z*a)).as_eq (by linear_combination -eq)

theorem odd_change (om : Odd m) (od : Odd d) (eq : n=m+4*d)
    (hx : D.rd X ≠ 0) (cx : D.rd X^3=1) (xn : D.rd X^n=D.rd X^m)
    (et : D.Lo (X^m-D.lf (D.rd X^m)) t) (e : 3*t=D.e) (pt : 0<t) :
    D.Lo (X^n-X^m-(X^m-D.lf (D.rd X^m))^4) (4*t+1) := by
  obtain ⟨w,hw,hX⟩ := parameter D hx
  let a := D.lf (D.rd X^m)
  let v := 1+w
  have hv : D.rd v=1 := by simp [v,hw]
  have he : X^m=a*v^m := by unfold a v; rw [D.lf_zp,← zp_mul,← hX]
  have hn : X^n=X^m*v^(4*d) := by
    calc
      _ = D.lf (D.rd X^n)*v^n := by unfold v; rw [D.lf_zp,← zp_mul,← hX]
      _ = _ := by rw [xn,eq,zp_add (principal hv),he]; unfold a; ring
  have na : D.rd a ≠ 0 := by unfold a; rw [D.rd_lf]; exact zpow_ne_zero _ hx
  have ha : a^4=a := by
    have g : a^3=1 := by unfold a; rw [← map_pow,field_comm,cx,one_zpow,map_one]
    rw [pow_succ,g,one_mul]
  have ev : D.Lo (a*(v^m-1)) t := et.as_eq (by rw [he]; unfold a; ring)
  have lo : D.Lo (v^m-1) t := ((D.un _).mp na).dvd_mul_left.mp ev
  have h := fourth_exact om hv lo od e.symm pt
  have j := et.mul (lo.pow 4)
  rw [hn,show X^m-D.lf (D.rd X^m) = a*(v^m-1) by rw [he]; unfold a; ring,mul_pow,ha]
  exact (h.left (X^m)).combine j (by unfold a; ring) le_rfl (by omega)

theorem odd_step (om : Odd m) (od : Odd d) (eq : n=m+4*d)
    (hx : D.rd X ≠ 0) (cx : D.rd X^3=1) (xn : D.rd X^n=D.rd X^m)
    (et : D.Lo (X^m-D.lf (D.rd X^m)) t) (e : 3*t=D.e) (pt : 0<t)
    (st : t<s) (ru : D.rd u=1) (lo : D.Lo (u^m-1) s) :
    let z := X^m*(u^m-1)
    D.Lo (X^n*(u^n-1)-(z+(X^m-D.lf (D.rd X^m))^4*(u^m-1)+z^4)) (s+4*t+1) := by
  intro z
  have h := odd_change D om od eq hx cx xn et e pt
  have H := odd_four om ru lo od e.symm st.le
  rw [ite_eq_right st.ne] at H
  have a : D.Lo (X^n*u^m-(X^m)^4) t := by
    apply D.same.mp
    have y := (teich_pow D om hx et n).eq
    rw [xn] at y
    have l : D.tr t (u^m)=1 := by rw [(lo.down st.le).eq,map_one]
    have he : (D.lf (D.rd X^m))^4 = D.lf (D.rd X^m) := by
      rw [pow_succ,← map_pow D.lf _ 3,field_comm,cx,one_zpow,map_one,one_mul]
    rw [map_mul,l,y,mul_one,map_pow (D.tr t) _ 4,et.eq,← map_pow (D.tr t) _ 4,he]
  have b := a.mul (lo.pow 4)
  have j := h.mul lo
  refine (((H.left (X^n*u^m)).add (b.down ?_)).add (j.down ?_)).as_eq ?_
  · omega
  · omega
  · unfold z; rw [eq,zp_add (principal ru)]; ring

end MSW.Place.ZCyclo
