module

public import MSW.Trace

@[expose] public section
namespace MSW.Rec

/-!
For the cubic with vanishing second elementary symmetric function, the
trace at index −1 is zero. Starting the same integral recurrence at this
index leaves at most one zero at positive indices. The proof uses the
companion matrix lifting lemmas from the positive-index argument.
-/

variable {C : Rec} {p d j : ℕ}

private def OnePositive (C : Rec) : Prop :=
  ∀ ⦃b c : ℕ⦄, b < c → C.tr b = 0 → C.tr c = 0 → False

private def before (C : Rec) : V := (0,3,C.r)

private def ShiftCheck (C : Rec) (p d j : ℕ) : Bool :=
  C.Cert p d j (d-1) && (C.run C.before d).1 % (p : ℤ)^2 != 0

private theorem onePositive (hp : p.Prime) (gt : 2 < p) (dp : 0 < d)
    (hs : C.s = 0) (cert : C.ShiftCheck p d j) : C.OnePositive := by
  simp only [ShiftCheck,Cert,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at cert
  have h := cycle cert.1.1
  have shifted : C.run C.before 1 = C.start := by
    simp [run,step,before,start,hs]
  obtain ⟨y,hy⟩ := h C.before
  have nd : ¬ (p:ℤ) ∣ y.1 := by
    rintro ⟨z,hz⟩
    apply cert.2
    rw [hy,Prod.fst_add,Prod.smul_fst,smul_eq_mul,hz]
    exact Int.emod_eq_zero_of_dvd ⟨z, by simp [before,pow_two,mul_assoc]⟩
  have miss (n : ℕ) (e : C.tr n = 0) : n % d ≠ d - 1 := by
    intro eq
    have idx : d * (n/d+1) = 1+n := by
      have := Nat.mod_add_div n d
      rw [Nat.mul_add,mul_one]
      omega
    have hne := h.noReturn hp gt (n/d+1) (Nat.succ_pos _) (dvd_refl (p:ℤ))
      (by exact_mod_cast hp.ne_zero) hy nd
    rw [idx,C.add,shifted] at hne
    exact hne e
  have aux (n : ℕ) (e : C.tr n = 0) :=
    (cert.1.2 (n%d) (Nat.mod_lt _ dp)).resolve_left (not_not.mpr (h.reduce e))
  intro b c bc eb ec
  have same := ((aux b eb).1.resolve_right (miss b eb)).trans
    ((aux c ec).1.resolve_right (miss c ec)).symm
  exact h.simple hp gt (aux b eb).2 bc same (ec.trans eb.symm)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem inverse_pair {i : ℤ} (hl : -6 ≤ i) (hr : i < 0) {b c : ℕ} (bc : b<c)
    (eb : tr ⟨i,0,i^2⟩ b = 0) (ec : tr ⟨i,0,i^2⟩ c = 0) : False := by
  suffices h : OnePositive ⟨i,0,i^2⟩ from h bc eb ec
  have h : i = -1 ∨ i = -2 ∨ i = -3 ∨ i = -4 ∨ i = -5 ∨ i = -6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · refine onePositive (p:=59) (d:=58) (j:=57) (by decide) (by decide) (by decide) rfl ?_
    decide +kernel
  · refine onePositive (p:=23) (d:=22) (j:=8) (by decide) (by decide) (by decide) rfl ?_
    decide +kernel
  · refine onePositive (p:=47) (d:=46) (j:=3) (by decide) (by decide) (by decide) rfl ?_
    decide +kernel
  · refine onePositive (p:=47) (d:=23) (j:=4) (by decide) (by decide) (by decide) rfl ?_
    decide +kernel
  · refine onePositive (p:=53) (d:=52) (j:=5) (by decide) (by decide) (by decide) rfl ?_
    decide +kernel
  · refine onePositive (p:=31) (d:=30) (j:=8) (by decide) (by decide) (by decide) rfl ?_
    decide +kernel

end MSW.Rec
