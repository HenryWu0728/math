module

public import MSW.Global
public import MSW.SignedRec

@[expose] public section
noncomputable section
namespace MSW
variable {F : Type*} [Field F] [CharZero F] {x y : F} {a b c : ℕ} {I J K D : ℚ}

/-- Inverting all coordinates interchanges the first and third invariants.
The trace argument uses only the first three invariants, so take gap zero. -/
private theorem reciprocal_invariants {d : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (inv : Invariants d I J K D x y) :
    Invariants 0 K J I 0 x⁻¹ y⁻¹ := by
  constructor
  · rw [inv.second]
    field_simp
    ring
  · rw [inv.joint]
    field_simp
    ring
  · rw [inv.first]
    field_simp
    ring
  · simp

/-- When the first symmetric sum vanishes, a positive zero at any index
greater than one forces a positive trace parameter for the reciprocal cubic. -/
private theorem positive_reciprocal (hx : x ≠ 0) (hy : y ≠ 0)
    (nt : ¬ Torsion x y) (hb : 0 < b) (bc : b<c)
    (zc : S x y c = 0) (s : x+y+1 = 0)
    (inv : Invariants (c-b) I J K D x y) : 0 < K := by
  have ht : x*y+x+y ≠ 0 := by
    intro he
    apply nt
    refine ⟨3, by decide, ?_, ?_⟩
    · linear_combination (x-1)*((x+1)*s-he)
    · linear_combination (y-1)*((y+1)*s-he)
  obtain ⟨l,k,hl,he⟩ : ∃ l k : ℕ, l ≤ 2 ∧ 2*l+3*k=c := by
    by_cases h0 : c%3=0
    · exact ⟨0,c/3,by decide,by omega⟩
    by_cases h1 : c%3=1
    · exact ⟨2,c/3-1,by decide,by omega⟩
    · exact ⟨1,c/3,by decide,by omega⟩
  exact Trace.relationPos hl he
    (Trace.makeRelation hx hy ht s inv.second zc (hb.trans bc) hl he)

private theorem exclude_positive_pair {i : ℤ} (ni : i ≠ 0) (bc : b<c)
    (zb : S x y b = 0) (zc : S x y c = 0) (h : Rec.Represents ⟨i,0,i^2⟩ x y) : False := by
  by_cases pos : 0 < i
  · exact (Rec.positive i pos b).ne' (h.zero zb)
  by_cases small : -6 ≤ i
  · exact Rec.inverse_pair small (by omega) bc (h.zero zb) (h.zero zc)
  obtain ⟨t,u,v,w⟩ := h
  change (i:F) = _ at u
  change ((0:ℤ):F) = _ at v
  change ((i^2:ℤ):F) = _ at w
  have h' : Rec.Represents ⟨-i,0,-(-i)^2⟩ x y := by
    refine ⟨-t,?_,?_,?_⟩
    · change ((-i:ℤ):F) = _
      push_cast; rw [u]; ring
    · change ((0:ℤ):F) = _
      rw [v]; ring
    · change ((-(-i)^2:ℤ):F) = _
      rw [neg_sq,Int.cast_neg,w]; ring
  exact (Rec.large (-i) (by omega) b).ne' (h'.zero zb)

/-- Under rationality and the finite-place restrictions, the indices
`-a,b,c` cannot be three zeros of a nontorsion triple. -/
theorem signed_global_exclusion {a b c : ℕ} (_ha : 0<a) (hb : 0<b) (bc : b<c)
    (cop : (a.gcd b).gcd c=1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (nt : ¬ Torsion x y) (za : S x⁻¹ y⁻¹ a = 0) (zb : S x y b = 0) (zc : S x y c = 0)
    {I J K D : ℚ} (inv : Invariants (c-b) I J K D x y)
    (hi : IntegralInvariants b c a I J K) (intK : ∃ k : ℤ, K=k) : False := by
  obtain ⟨i,ii⟩ := hi.first
  obtain ⟨k,hk⟩ := intK
  have scale {j : ℤ} := main_scale (j:=j) (a:=b) (b:=c) (c:=b) ⟨hx,hy,zb,zc,zb⟩ inv ii
  have back {j : ℤ} := main_scale (j:=j) (a:=a) (b:=a) (c:=a)
    ⟨inv_ne_zero hx,inv_ne_zero hy,za,za,za⟩
    (by rw [Nat.sub_self]; exact reciprocal_invariants hx hy inv :
      Invariants (a-a) K J I 0 x⁻¹ y⁻¹) hk
  rcases hi.joint with j|j
  · by_cases ns : x+y+1 = 0
    · have pk : 0 < k := by
        have hp := positive_reciprocal hx hy nt hb bc zc ns inv
        rw [hk] at hp
        exact_mod_cast hp
      have h := back (j:=0) (by simpa)
      rw [mul_zero] at h
      exact (Rec.positive k pk a).ne' (h.zero za)
    · have ni : i ≠ 0 := by
        intro z
        have h := inv.first
        rw [ii,z] at h
        exact (div_ne_zero (pow_ne_zero 3 ns) (mul_ne_zero hx hy)) (by simpa using h.symm)
      have h := scale (j:=0) (by simpa)
      rw [mul_zero] at h
      exact exclude_positive_pair ni bc zb zc h
  · have ik : I*K = 8 := by
      have hj := inv.joint
      rw [j] at hj
      apply Rat.cast_injective (α:=F)
      push_cast at hj ⊢
      rw [inv.first,inv.second]
      calc
        _ = ((x+y+1)*(x*y+x+y)/(x*y))^3 := by field_simp
        _ = 8 := by rw [← hj]; norm_num
    rw [ii,hk] at ik
    have mul : (8:ℤ) = i*k := by exact_mod_cast ik.symm
    have dv {n : ℕ} {t : ℤ} (hd : t ∣ 8)
        (e : Rec.tr ⟨t,-t*2,t^2⟩ n = 0) : 2 ∣ n := by
      rw [show -t*2 = -2*t by ring] at e
      have bad : ¬Odd n := fun hn ↦ Rec.joint hd n hn e
      rw [Nat.odd_iff] at bad
      omega
    have h := scale (j:=2) (by simpa)
    have g := back (j:=2) (by simpa)
    have di : i ∣ 8 := ⟨k,mul⟩
    have dk : k ∣ 8 := ⟨i,mul.trans (mul_comm _ _)⟩
    have bad := Nat.dvd_gcd (Nat.dvd_gcd (dv dk (g.zero za)) (dv di (h.zero zb)))
      (dv di (h.zero zc))
    rw [cop] at bad
    omega

end MSW
