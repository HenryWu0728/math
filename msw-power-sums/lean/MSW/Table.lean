module

public import MSW.Certificate

@[expose] public section
namespace MSW.Rec

def OddCert (C : Rec) (p d : ℕ) : Bool :=
  C.Check p d && (List.range d).all fun n ↦ n%2 == 0 || C.tr n % (p:ℤ) != 0

def NonOdd (C : Rec) : Prop := ∀ n : ℕ, Odd n → C.tr n ≠ 0

theorem nonodd {C : Rec} {p d : ℕ} (dp : 0<d) (ev : 2 ∣ d)
    (cert : C.OddCert p d) : C.NonOdd := by
  simp only [OddCert,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq] at cert
  intro n hn e
  have h := (cert.2 (n%d) (Nat.mod_lt _ dp)).resolve_right
    (not_not.mpr ((cycle cert.1).reduce e))
  rw [Nat.mod_mod_of_dvd n ev, Nat.odd_iff.mp hn] at h
  contradiction

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem third : Few ⟨0,-3,9⟩ := by
  · refine few (p:=71) (d:=70) (i:=1) (j:=9) (by decide) (by decide) (by decide) ?_
    decide +kernel

theorem first {k : ℕ} (hk : k ∣ 60) : Few ⟨0,-k,k⟩ := by
  have list : ∀ n : Fin 61, n.val ∣ 60 → n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨ n.val = 6 ∨ n.val = 10 ∨ n.val = 12 ∨ n.val = 15 ∨ n.val = 20 ∨ n.val = 30 ∨ n.val = 60 := by decide +kernel
  have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 10 ∨ k = 12 ∨ k = 15 ∨ k = 20 ∨ k = 30 ∨ k = 60 :=
    list ⟨k,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hk)⟩ hk
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine few (p:=47) (d:=46) (i:=1) (j:=11) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=71) (d:=70) (i:=1) (j:=13) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=11) (d:=10) (i:=1) (j:=1) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=79) (d:=78) (i:=1) (j:=8) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=37) (d:=36) (i:=1) (j:=14) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=13) (d:=12) (i:=1) (j:=1) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=19) (d:=18) (i:=1) (j:=1) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=31) (d:=30) (i:=1) (j:=16) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=109) (d:=108) (i:=1) (j:=1) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=41) (d:=20) (i:=1) (j:=1) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=61) (d:=60) (i:=1) (j:=1) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=73) (d:=72) (i:=1) (j:=1) (by decide) (by decide) (by decide) ?_
    decide +kernel

theorem inverse {i : ℤ} (hl : -6 ≤ i) (hr : i < 0) : Few ⟨i,0,i^2⟩ := by
  have h : i = -1 ∨ i = -2 ∨ i = -3 ∨ i = -4 ∨ i = -5 ∨ i = -6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · refine few (p:=59) (d:=58) (i:=57) (j:=57) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=23) (d:=22) (i:=8) (j:=21) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=47) (d:=46) (i:=3) (j:=45) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=47) (d:=23) (i:=4) (j:=22) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=53) (d:=52) (i:=5) (j:=51) (by decide) (by decide) (by decide) ?_
    decide +kernel
  · refine few (p:=31) (d:=30) (i:=8) (j:=29) (by decide) (by decide) (by decide) ?_
    decide +kernel

theorem joint {i : ℤ} (hd : i ∣ 8) : NonOdd ⟨i,-2*i,i^2⟩ := by
  have d : i.natAbs ∣ 8 := Int.natAbs_dvd_natAbs.mpr hd
  have list : ∀ n : Fin 9, n.val ∣ 8 → n.val = 1 ∨ n.val = 2 ∨ n.val = 4 ∨ n.val = 8 :=
    by decide +kernel
  have h' : i.natAbs = 1 ∨ i.natAbs = 2 ∨ i.natAbs = 4 ∨ i.natAbs = 8 :=
    list ⟨i.natAbs,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d
  have h : i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8 ∨ i = -1 ∨ i = -2 ∨ i = -4 ∨ i = -8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact nonodd (p:=7) (d:=24) (by decide) (by decide) (by decide +kernel)
  · exact nonodd (p:=11) (d:=110) (by decide) (by decide) (by decide +kernel)
  · exact nonodd (p:=11) (d:=110) (by decide) (by decide) (by decide +kernel)
  · exact nonodd (p:=7) (d:=24) (by decide) (by decide) (by decide +kernel)
  · exact nonodd (p:=7) (d:=42) (by decide) (by decide) (by decide +kernel)
  · exact nonodd (p:=11) (d:=70) (by decide) (by decide) (by decide +kernel)
  · exact nonodd (p:=11) (d:=70) (by decide) (by decide) (by decide +kernel)
  · exact nonodd (p:=7) (d:=42) (by decide) (by decide) (by decide +kernel)

end MSW.Rec
