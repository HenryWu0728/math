module

public import MSW.ZSlopeOrder

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZWindow
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2] [CharZero R]
variable {x y T Z : R} {m e : ℤ} {h i p q t : ℕ}

theorem dyadic (hm : Odd m) (he : Odd e) (me : m < e) (hx : D.rd x ≠ 0)
    (hy : D.rd y ≠ 0) (zm : ZS x y m=0) (ze : ZS x y e=0)
    (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (ht : 0<t) (th : t*h=D.e) (hh : 2≤h)
    (shape : Even h ∨ ∃ s : ℕ, h=2^s ∨ (h=2^s+1 ∧ (D.rd x^m)^(2^s)=D.rd x^m)) :
    ∃ i : ℕ, h=2^i*2 := by
  rcases shape with ev|⟨s,hs|⟨hs,f⟩⟩
  · let i := Nat.log 2 (h-1)
    have hp : 2^i < h := by
      have : 2^i ≤ h-1 := Nat.pow_log_le_self 2 (by omega)
      omega
    have hq := Nat.lt_pow_succ_log_self (by decide : 1<2) (h-1)
    rw [pow_succ] at hq
    refine ⟨i,?_⟩
    by_contra ne
    change h-1<2^i*2 at hq
    exact first_order D hm he me hx hy zm ze et ey ht th rfl rfl hp (by omega) (.inl ev)
  · cases s with
    | zero => simp at hs; omega
    | succ s => exact ⟨s,hs.trans (pow_succ _ _)⟩
  · by_cases nz : s=0
    · exact ⟨0,by simpa [nz] using hs⟩
    have sp : 2 ≤ 2^s := Below.succPow (Nat.pos_of_ne_zero nz)
    exact (first_order D hm he me hx hy zm ze et ey ht th (i:=s) rfl rfl
      (by omega) (by omega) (.inr f)).elim

theorem dyadic_eq (hm : Odd m) (he : Odd e) (me : m < e) (hx : D.rd x ≠ 0)
    (hy : D.rd y ≠ 0) (zm : ZS x y m=0) (ze : ZS x y e=0)
    (et : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (ht : 0<t) (th : t*h=D.e) (hp : p=2^i) (hq : h=p*2)
    (eT : T=x^m-D.lf (D.rd x^m)) (hz : T^h=2*Z) :
    let A := D.rd x^m
    let B := D.rd y^m
    D.Lo (Z*(D.lf ((A^h)^2+A)+T) - D.lf ((A*B)^h)*(D.lf (A^h+A)+T)) (2*t) := by
  intro A B
  have ex : D.Ex T t := eT.symm ▸ D.zodd_ex hm hx et
  have uz : D.rd Z ≠ 0 := by
    have ez := (ex.pow h).div D.at_two hz
    rw [th,Nat.sub_self] at ez
    obtain ⟨w,hw,ew⟩ := ez
    simpa [ew]
  have pp : 0<p := hp ▸ pow_pos (by decide) _
  have lt : t*p < D.e := th ▸ Nat.mul_lt_mul_of_pos_left (by omega) ht
  have le : 2*t ≤ D.e := by
    rw [← th,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨c,hc,ec⟩ := odd_eq D hm he me hx hy zm ze et ey hp hq lt hz eT
  rw [hc th] at ec
  let U := D.lf (A*B)
  let W (n : ℕ) := D.lf (A^n+A)
  have l : D.Lo (U^h*(Z*(W h+T)+T^p*U^p*(W p+T))+Z^2*(W (h*2)+T)) D.e := by
    apply D.vanish.mp
    simp only [U,W,A,B,map_add,map_mul,map_pow,D.to_co le_rfl,pow_mul]
    simpa only [one_mul,C,map_pow] using ec
  have u : D.Lo (T^p*(W p+T)) (2*t) := by
    by_cases one : p=1
    · simpa [W,one,CharTwo.add_self_eq_zero,pow_two,two_mul,mul_two] using ex.lo.mul ex.lo
    · exact ((ex.lo.pow _).down (show 2*t ≤ t*p by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega))).right _
  have l' := (l.down le).sub ((u.left (U^p)).left (U^h))
  have v : D.Lo (Z*(Z*(W (h*2)+T)+U^h*(W h+T))) (2*t) := l'.as_eq (by ring)
  have g : D.Lo (Z*(W (h*2)+T)+U^h*(W h+T)) (2*t) :=
    ((D.un _).mp uz).dvd_mul_left.mp v
  rw [← pow_mul, map_pow D.lf (A*B)]
  change D.Lo (Z*(W (h*2)+T)-U^h*(W h+T)) (2*t)
  exact (g.sub ((D.at_two.lo.down le).right (U^h*(W h+T)))).as_eq (by ring)

end MSW.Place.ZWindow
