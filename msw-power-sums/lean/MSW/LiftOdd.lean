module

public import MSW.LiftEst

@[expose] public section
noncomputable section
namespace MSW.Place.Lift
open Cyclo Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]
variable {x X u T : R} {m n d s t : ℕ}

theorem teich_pow (om : Odd m) (hx : D.rd X ≠ 0)
    (et : D.Lo (X^m-D.lf (D.rd X^m)) t) (j : ℕ) :
    D.Lo (X^j-D.lf (D.rd X^j)) t := by
  apply D.same.mp
  rw [map_pow D.lf,map_pow,map_pow,(D.odd_dist om hx |>.mp et).eq]

theorem odd_change (om : Odd m) (od : Odd d) (eq : n=m+4*d)
    (hx : D.rd X ≠ 0) (cx : D.rd X^3=1) (xn : D.rd X^n=D.rd X^m)
    (et : D.Lo (X^m-D.lf (D.rd X^m)) t) (e : 3*t=D.e) (pt : 0<t) :
    D.Lo (X^n-X^m-(X^m-D.lf (D.rd X^m))^4) (4*t+1) := by
  obtain ⟨w,hw,hX⟩ := parameter D hx
  let a := D.lf (D.rd X^m)
  let v := 1+w
  have hv : D.rd v=1 := by simp [v,hw]
  have he : X^m=a*v^m := by unfold a v; rw [map_pow,← mul_pow,← hX]
  have hn : X^n=X^m*v^(4*d) := by
    calc
      _ = D.lf (D.rd X^n)*v^n := by unfold v; rw [map_pow,← mul_pow,← hX]
      _ = _ := by rw [xn,eq,pow_add,he]; unfold a; ring
  have na : D.rd a ≠ 0 := by unfold a; rw [D.rd_lf]; exact pow_ne_zero _ hx
  have ha : a^4=a := by
    have g : a^3=1 := by unfold a; rw [← map_pow,pow_right_comm,cx,one_pow,map_one]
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
      rw [pow_succ,← map_pow D.lf _ 3,pow_right_comm,cx,one_pow,map_one,one_mul]
    rw [map_mul,l,y,mul_one,map_pow (D.tr t) _ 4,et.eq,← map_pow (D.tr t) _ 4,he]
  have b := a.mul (lo.pow 4)
  have j := h.mul lo
  refine (((H.left (X^n*u^m)).add (b.down ?_)).add (j.down ?_)).as_eq ?_
  · omega
  · omega
  · unfold z; rw [eq,pow_add u]; ring

end MSW.Place.Lift
