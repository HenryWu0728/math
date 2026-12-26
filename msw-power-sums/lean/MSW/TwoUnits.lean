module

public import MSW.Two

@[expose] public section

/-! Unit coordinates at two before using the local classification. -/
noncomputable section
namespace MSW
namespace TwoUnits
open MSW.Finite

local notation "K" => PadicAlgCl 2
local notation "ρ" => (2:ℝ)⁻¹

variable {x y : K} {a b c m n k : ℕ}

private theorem half : ‖(2:K)‖ = ρ := by simpa using primeNorm (p:=2)

private theorem near_frob (hs : ‖x‖ < 1) (k : ℕ) :
    ‖((1+x)^(2^k)-1)-x^(2^k)‖ < ρ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let t := (1+x)^(2^k)-1
    have ht : ‖t‖ < 1 := (powerStep hs.le _).trans_lt hs
    have e : ‖(2:K)*t‖ < ρ := by
      rw [norm_mul,half]
      exact mul_lt_of_lt_one_right (by norm_num) ht
    have f := (powerDiff ht.le (powerLe hs.le (2^k)) 2).trans_lt ih
    rw [pow_succ,pow_mul,pow_mul]
    convert addLt f e using 2
    unfold t
    ring

private theorem forbid (hs : ‖x‖ < 1) (hm : Odd m) (hk : 0 < k)
    (sm : S x y m=0) (sn : S x y (m*2^k)=0) : False := by
  have hx : ‖x^m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs hm.pos.ne'
  have ev : Even (2^k) := even_iff_two_dvd.mpr (dvd_pow_self _ hk.ne')
  have e : (1+x^m)^(2^k) = -(1+(x^m)^(2^k)) := by
    rw [oddPower sm hm,hm.neg_pow,ev.neg_pow,←pow_mul,←pow_mul]
    exact eq_neg_of_add_eq_zero_right sn
  have f := near_frob hx k
  rw [e,show -(1+(x^m)^(2^k))-1-(x^m)^(2^k) = -(2*(1+(x^m)^(2^k))) by ring,
    norm_neg,norm_mul,half,addLeft (by rw [norm_one,norm_pow];exact pow_lt_one₀ (norm_nonneg _) hx (by positivity)),norm_one,mul_one] at f
  exact lt_irrefl _ f

private theorem distance (hs : ‖x‖ < 1) (hm : Odd m) (k : ℕ) :
    ‖((1+x^m)^(2^k)+1)-x^(m*2^k)‖ = ρ := by
  have hx : ‖x^m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs hm.pos.ne'
  rw [pow_mul,show (1+x^m)^(2^k)+1-(x^m)^(2^k)=2+(((1+x^m)^(2^k)-1)-(x^m)^(2^k)) by ring,
    addLeft (by rw [half]; exact near_frob hx k),half]

private theorem high_index (hx : x ≠ 0) (hs : ‖x‖ < 1) (hm : Odd m) (hn : Even n)
    (np : 0<n) (sm : S x y m=0) (sn : S x y n=0) :
    ∃ k : ℕ, 0<k ∧ ‖(1+x^m)^(2^k)+1‖ = ‖x‖^n ∧ ‖x‖^n ≤ ρ ∧
      (‖x‖^n < ρ → ‖x‖^(m*2^k)=ρ) := by
  obtain ⟨k,d,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd np.ne' 2 (by decide)
  have kp : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at eq
    exact nd (eq ▸ even_iff_two_dvd.mp hn)
  have hd := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp nd)
  let u := (1+x^m)^(2^k)+1
  have e := distance hs hm k
  have eu : ‖u‖ < 1 := by
    have f := addLt (e.trans_lt (by norm_num : ρ < 1))
      (show ‖x^(m*2^k)‖ < 1 by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs (mul_ne_zero hm.pos.ne' (by positivity)))
    rwa [sub_add_cancel] at f
  have val : ‖u‖ = ‖x‖^n := by
    have v := powerUnit (show ‖-u‖ < 1 by rwa [norm_neg]) (natUnit nd)
    rw [show 1+ -u = -((1+x^m)^(2^k)) by unfold u;ring,hd.neg_pow,←pow_mul,←eq,
      show -(1+x^m)^n-1 = -((1+x^m)^n+1) by ring,norm_neg,norm_neg,
      evenNorm hs hm hn np sm sn] at v
    exact v.symm
  refine ⟨k,kp,val,?_,?_⟩
  · by_contra! high
    have v := addRight (x:=-(u-x^(m*2^k))) (y:=u) (by rw [norm_neg,val]; exact e.trans_lt high)
    rw [show -(u-x^(m*2^k))+u=x^(m*2^k) by ring,norm_pow,val] at v
    have r := (pow_right_strictAnti₀ (norm_pos_iff.mpr hx) hs).injective v
    exact forbid hs hm kp sm (r.symm ▸ sn)
  · intro low
    have v := addLeft (x:=u-x^(m*2^k)) (y:=-u) (by rw [norm_neg,val]; exact low.trans_eq e.symm)
    rw [show u-x^(m*2^k)+ -u= -(x^(m*2^k)) by ring,norm_neg,norm_pow] at v
    exact v.trans e

private theorem two_even (hx : x ≠ 0) (hs : ‖x‖ < 1)
    (hm : Odd m) (hb : Even b) (hc : Even c) (bp : 0<b) (bc : b<c)
    (sm : S x y m=0) (sb : S x y b=0) (sc : S x y c=0) : False := by
  obtain ⟨j,_,vj,bj,ej⟩ := high_index hx hs hm hb bp sm sb
  obtain ⟨k,kp,vk,_,ek⟩ := high_index hx hs hm hc (bp.trans bc) sm sc
  have anti := pow_right_strictAnti₀ (norm_pos_iff.mpr hx) hs
  have eq := ek ((anti bc).trans_le bj)
  have low : ‖x‖^b < ρ := by
    refine lt_of_le_of_ne bj (fun h => ?_)
    have e := anti.injective (eq.trans h.symm)
    exact forbid hs hm kp sm (e.symm ▸ sb)
  have same := Nat.eq_of_mul_eq_mul_left hm.pos (anti.injective ((ej low).trans eq.symm))
  rw [same,vk] at vj
  exact (anti bc).ne vj

private theorem two_odd (hx : x ≠ 0) (hs : ‖x‖ < 1)
    (ha : Odd a) (hb : Odd b) (ab : a < b) (sa : S x y a=0) (sb : S x y b=0) : False :=
  Nat.not_even_iff_odd.mpr hb (even_iff_two_dvd.mpr (oddPair hx hs ha.pos ab ha hb sa sb).1)

theorem all (d : CKW.Degrees a b c) : UnitsAtTwo a b c := by
  intro x y p h
  refine h.1.eq_or_lt.resolve_right (fun hs => ?_)
  have bp := d.ap.trans d.ab
  have ac := d.ab.trans d.bc
  rcases Nat.even_or_odd a with ha|ha <;> rcases Nat.even_or_odd b with hb|hb
  · rcases Nat.even_or_odd c with hc|hc
    · have h : 2 ∣ (a.gcd b).gcd c := Nat.dvd_gcd (Nat.dvd_gcd (even_iff_two_dvd.mp ha)
        (even_iff_two_dvd.mp hb)) (even_iff_two_dvd.mp hc)
      rw [d.gcd] at h
      exact Nat.prime_two.not_dvd_one h
    exact two_even p.hx hs hc ha hb d.ap d.ab p.zc p.za p.zb
  · rcases Nat.even_or_odd c with hc|hc
    · exact two_even p.hx hs hb ha hc d.ap ac p.zb p.za p.zc
    exact two_odd p.hx hs hb hc d.bc p.zb p.zc
  · rcases Nat.even_or_odd c with hc|hc
    · exact two_even p.hx hs ha hb hc bp d.bc p.za p.zb p.zc
    exact two_odd p.hx hs ha hc ac p.za p.zc
  exact two_odd p.hx hs ha hb d.ab p.za p.zb

end TwoUnits

theorem units_at_two {a b c : ℕ} (d : CKW.Degrees a b c) : UnitsAtTwo a b c := TwoUnits.all d

end MSW
