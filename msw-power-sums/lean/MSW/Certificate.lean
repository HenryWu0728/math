module

public import MSW.Sequence
public import CKW.Units

@[expose] public section
namespace MSW.Rec
variable {a b c p d i j : ℕ} {C : Rec} {v w : V}

def Returns (C : Rec) (p d : ℕ) (v : V) : Bool :=
  let t := C.run v d
  (t.1-v.1) % (p:ℤ) == 0 && (t.2.1-v.2.1) % (p:ℤ) == 0 && (t.2.2-v.2.2) % (p:ℤ) == 0

def Check (C : Rec) (p d : ℕ) : Bool :=
  C.Returns p d (1,0,0) && C.Returns p d (0,1,0) && C.Returns p d (0,0,1)

theorem returns (r : C.Returns p d v) : ∃ w, C.run v d = v + (p:ℤ) • w := by
  simp only [Returns,Bool.and_eq_true,beq_iff_eq,← Int.dvd_iff_emod_eq_zero] at r
  obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,⟨z,hz⟩⟩ := r
  refine ⟨(x,y,z),?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> omega

theorem cycle (r : C.Check p d) : C.Cycle d p := by
  simp only [Check,Bool.and_eq_true] at r
  obtain ⟨x,hx⟩ := returns r.1.1
  obtain ⟨y,hy⟩ := returns r.1.2
  obtain ⟨z,hz⟩ := returns r.2
  rintro ⟨l,m,n⟩
  refine ⟨l • x + m • y + n • z,?_⟩
  have h : (l,m,n) = (0:V) + l • ((1,0,0):V) + m • ((0,1,0):V) + n • ((0,0,1):V) := by
    ext <;> simp
  have zero : C.run 0 d = 0 := by
    suffices hh : ∀ k, C.run 0 k = 0 from hh d
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [run,ih]; ext <;> simp [step]
  rw [h,C.lin,C.lin,C.lin,zero,hx,hy,hz]
  module

theorem Cycle.congr (h : C.Cycle d p) (m : ℕ) (v : V) :
    ∃ w, C.run v (d*m) = v + (p:ℤ) • w := by
  induction m with
  | zero => exact ⟨0,by simp [run]⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨u,hu⟩ := h v
    exact ⟨u+C.run w d,by rw [Nat.mul_succ,C.add,hw,C.lin,hu,smul_add,add_assoc]⟩

theorem Cycle.reduce (h : C.Cycle d p) {n : ℕ} (e : C.tr n = 0) :
    C.tr (n%d) % (p:ℤ) = 0 := by
  obtain ⟨w,hw⟩ := h.congr (n/d) (C.run C.start (n%d))
  rw [← C.add,Nat.mod_add_div] at hw
  unfold tr at *
  rw [hw,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at e
  exact Int.emod_eq_zero_of_dvd ⟨-w.1, by linear_combination e⟩

theorem Cycle.simple (h : C.Cycle d p) (hp : p.Prime) (gt : 2 < p)
    {n : ℕ} (e : (C.tr (n%d+d) - C.tr (n%d)) % (p:ℤ)^2 ≠ 0)
    {m : ℕ} (lt : n < m) (same : n%d = m%d) : C.tr m ≠ C.tr n := by
  let x := C.run C.start (n%d)
  obtain ⟨y,hy⟩ := h x
  have ne : ¬ (p:ℤ) ∣ y.1 := by
    rintro ⟨z,hz⟩
    apply e
    unfold tr
    rw [C.add,hy,Prod.fst_add,Prod.smul_fst,smul_eq_mul,hz]
    exact Int.emod_eq_zero_of_dvd ⟨z,by unfold x; ring⟩
  let u := C.run C.start n
  have hu : u = C.run x (d*(n/d)) := by
    unfold x u
    rw [← C.add,Nat.mod_add_div]
  obtain ⟨w,hw⟩ := h.congr (n/d) y
  have trans : C.run u d = u + (p:ℤ) • (y + (p:ℤ) • w) := by
    rw [hu,← C.add,Nat.add_comm,C.add,hy,C.lin,hw]
  have ne' : ¬ (p:ℤ) ∣ (y + (p:ℤ) • w).1 := by
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    exact fun he ↦ ne ((dvd_add_left (dvd_mul_right (p:ℤ) w.1)).mp he)
  have nd := Nat.mod_add_div n d
  have md := Nat.mod_add_div m d
  have eq : m = n + d*(m/d-n/d) := by rw [Nat.mul_sub]; omega
  have pos : 0 < m/d-n/d := by
    by_contra! hs
    rw [Nat.eq_zero_of_le_zero hs,mul_zero,add_zero] at eq
    omega
  have bad := h.noReturn hp gt _ pos (dvd_refl (p:ℤ)) (by exact_mod_cast hp.ne_zero) trans ne'
  unfold tr
  rw [eq,C.add]
  exact bad

def Cert (C : Rec) (p d i j : ℕ) : Bool :=
  C.Check p d && (List.range d).all fun n ↦
    (C.tr n % (p:ℤ) != 0) ||
    ((n == i || n == j) && ((C.tr (n+d)-C.tr n) % (p:ℤ)^2 != 0))

def Few (C : Rec) := ∀ ⦃a b c : ℕ⦄, a < b → b < c →
  C.tr a = 0 → C.tr b = 0 → C.tr c = 0 → False

theorem few (hp : p.Prime) (gt : 2<p) (dp : 0<d) (cert : C.Cert p d i j) : C.Few := by
  simp only [Cert,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq] at cert
  have h := cycle cert.1
  have aux (n : ℕ) (e : C.tr n = 0) :=
    (cert.2 (n%d) (Nat.mod_lt _ dp)).resolve_left (not_not.mpr (h.reduce e))
  intro a b c ab bc ea eb ec
  have ne (n m : ℕ) (en : C.tr n = 0) (em : C.tr m = 0) (lt : n<m) :
      n%d ≠ m%d := fun eq ↦ h.simple hp gt (aux n en).2 lt eq (em.trans en.symm)
  have := ne a b ea eb ab
  have := ne a c ea ec (ab.trans bc)
  have := ne b c eb ec bc
  have := (aux a ea).1
  have := (aux b eb).1
  have := (aux c ec).1
  omega
end MSW.Rec
