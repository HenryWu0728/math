module

public import CKW.Distinct

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical

theorem tail_bound (j : ℕ) : 2*(j+2+1)<3^(j+2) := by
  induction j with
  | zero => decide
  | succ j ih => rw [show j.succ+2=j+2+1 by omega,pow_succ];omega

theorem pair_lo (ht : D.Ex p.T t) (he : D.e=t*3^i*2) (hi : i < s)
    (hz : D.Lo (p.eval p.A p.B (1+3^s*b)) (D.e*(s+1)+1)) :
    D.Lo (p.term s b i + p.term s b (i+1)) (D.e*(s-i+1)+1) := by
  have tp := ht.le p.small
  have ts : t ≤ D.e := by rw [he];nlinarith [show 0 < (3:ℕ)^i by positivity]
  let N := D.e*(s-i+1)+1
  have high (j : ℕ) (hj : j ≤ s) (h0 : j ≠ i) (h1 : j ≠ i+1) :
      D.tr N (p.term s b j)=0 := by
    apply Place.Lo.vanish
    apply (p.term_lo b hj ht.lo ts).down
    unfold N
    by_cases h : j < i
    · have := Nat.mul_le_mul_left D.e (show s-i+1 ≤ s-j by omega)
      have : 0 < t*3^j := by positivity
      omega
    obtain ⟨a,rfl⟩ : ∃ a, j=i+(a+2) := ⟨j-i-2,by omega⟩
    have rel : s-i+1=s-(i+(a+2))+(a+2+1) := by omega
    have h' := Nat.mul_lt_mul_of_pos_left (tail_bound a) (show 0 < t*3^i by positivity)
    rw [rel,Nat.mul_add D.e,he,pow_add,← Nat.mul_assoc t (3^i),Nat.mul_assoc (t*3^i) 2 (a+2+1)]
    omega
  rw [← p.sum_term] at hz
  have H := (hz.down (show N ≤ D.e*(s+1)+1 from Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (by omega)) _)).vanish
  rw [map_sum,← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show i < s+1 by omega)),
    Finset.sum_eq_single (i+1)] at H
  · rw [← map_add] at H; exact D.vanish.mp H
  · intro j hj hn
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
    exact high j (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hne hn
  · intro h; exact (h (Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩)).elim

theorem pair_eq (ht : D.Ex p.T t) (he : D.e=t*3^i*2) (hi : i < s)
    (hip : 0 < i) (hb : ¬3 ∣ b) {Z : R} (hZ : p.T^(2*3^i)=3*Z)
    (hz : D.Lo (p.eval p.A p.B (1+3^s*b)) (D.e*(s+1)+1))
    (hn : 2*t+1 ≤ D.e) :
    let F := D.co hn
    let X := D.tr (2*t+1) p.T
    D.tr (2*t+1) Z*(F (p.A^(3^(i+1))-p.A)-X) +
      F ((p.A*p.B)^(2*3^i))*(F (p.A^(3^i)-p.A)-X) = 0 := by
  have tp := ht.le p.small
  have hq : 3 ≤ 3^i := Nat.pow_le_pow_right (n:=3) (by decide) hip
  have hq' : 2*t+1 ≤ t*3^i := by nlinarith
  obtain ⟨v,hv,hl⟩ := p.slope ht (by omega)
  obtain ⟨u,hu,hu'⟩ := p.higher hv hl ht.lo (by omega) hip hi.le b
  obtain ⟨w,hw,hw'⟩ := p.higher hv hl ht.lo (by omega) (Nat.succ_pos i) hi b
  have pair := p.pair_lo ht he hi hz
  have hh : 3^(i+1) = 3^i + 2*3^i := by rw [pow_succ];omega
  rw [hu,hw,hh,pow_add p.T,hZ,show s-i=s-(i+1)+1 by omega,pow_succ (3:R)] at pair
  have main : D.Lo (u+Z*w) (2*t+1) := by
    apply ((D.at_three.pow (s-i)).mul (ht.pow (3^i))).cancel
    have hp : ((3:R)^(s-i)*p.T^(3^i))*(u+Z*w) =
        3^(s-(i+1))*3*p.T^(3^i)*u+3^(s-(i+1))*(p.T^(3^i)*(3*Z))*w := by
      rw [show s-i=s-(i+1)+1 by omega,pow_succ];ring
    rw [hp]
    apply pair.down
    rw [← show s-i=s-(i+1)+1 by omega,Nat.mul_add D.e (s-i),mul_one]
    omega
  have e := main.vanish
  rw [map_add,map_mul,hu' hn hq',hw' hn (by rw [hh,Nat.mul_add];omega)] at e
  let F := D.co hn
  let d := p.A*p.B
  have hd : d ≠ 0 := mul_ne_zero p.ha p.hb
  have hb' : (b:k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 b).mp hb
  let r := (b:k)⁻¹ * d^(3^(i+1))
  have h1 : F r * ((b:D.Layer (2*t+1))*F (d⁻¹^(3^i))) = F (d^(2*3^i)) := by
    rw [← map_natCast F,← map_mul,← map_mul]
    congr 1; unfold r; rw [hh,pow_add,inv_pow];field_simp
  have h2 : F r * ((b:D.Layer (2*t+1))*F (d⁻¹^(3^(i+1)))) = 1 := by
    rw [← map_natCast F,← map_mul,← map_mul]
    unfold r; rw [inv_pow,show (b:k)⁻¹*d^(3^(i+1))*(b*(d^(3^(i+1)))⁻¹)=1 by field_simp,map_one]
  dsimp only
  rw [← h1]
  linear_combination F r*e - D.tr (2*t+1) Z*(F (p.A^(3^(i+1))-p.A)-D.tr (2*t+1) p.T)*h2
