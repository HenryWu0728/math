module
public import CKW.ProfileUpper
public import CKW.ProfileRealize
public import CKW.ProfileFamily

@[expose] public section
noncomputable section
namespace CKW
namespace Profile

/-- All values of the minimum at units in the algebraic closure of ℚ₃. -/
def values (a b c : ℕ) : Set (WithTop ℝ) :=
  {v | ∃ x y : K₃, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
    min (v3 (S x y a)) (min (v3 (S x y b)) (v3 (S x y c))) = v}

def pairs (m d e l r : ℕ) : Set (F × F) :=
  {p | ∃ h z, Entry m d e l r p.1 p.2 h z}

/-- The finite test of Section 7, using l = k - 1. -/
def candidates (m d e l r : ℕ) : Set (WithTop ℝ) :=
  insert 1 {v | ∃ (x y : F) (h : ℕ) (z : F), Entry m d e l r x y h z ∧ level h = v}

variable {m d e k l r : ℕ}

theorem finite_candidates (hm : ¬3∣m) (hd : ¬3∣d) :
    (candidates m d e l r).Finite := by
  let t (p : F × F) := {v | ∃ h z, Entry m d e l r p.1 p.2 h z ∧ level h = v}
  have ht (p : F × F) (_ : p ∈ pairs m d e l r) : (t p).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨h,z,hp,rfl⟩ _ ⟨h',z',hq,rfl⟩
    exact congrArg level (hp.unique hq hm).1
  apply Set.Finite.insert
  have hp : (pairs m d e l r).Finite := finite_pairs hm hd
  apply (hp.biUnion ht).subset
  rintro v ⟨x,y,h,z,p,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨(x,y),⟨h,z,p⟩,h,z,p,rfl⟩

private theorem bounded {v : WithTop ℝ} (hv : v ∈ candidates m d e l r) : v ≤ level (3^r) := by
  rcases Set.mem_insert_iff.mp hv with rfl|⟨x,y,h,z,p,rfl⟩
  · rw [level,← WithTop.coe_one,WithTop.coe_le_coe]
    exact le_add_of_nonneg_right (by positivity)
  · rw [level,level,WithTop.coe_le_coe]
    apply add_le_add le_rfl
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p.ge) (by norm_num)

private theorem baseline (a b c : ℕ) : 1 ∈ values a b c := by
  refine ⟨1,1,norm_one,norm_one,?_⟩
  have h (j : ℕ) : S (1:K₃) 1 j = 3 := by norm_num [S]
  simp only [h,normal,min_self]

theorem optimum (hm : ¬3∣m) (hd : ¬3∣d) (he : ¬3∣e) (hr : 0<r) :
    ∃ b, IsGreatest (values m (d*3^(l+1)) (e*3^(l+r+1))) b ∧
      IsGreatest (candidates m d e l r) b ∧ b ≤ level (3^r) := by
  obtain ⟨b,hb,maxb⟩ := (finite_candidates (e:=e) (l:=l) (r:=r) hm hd).exists_maximal
    ⟨1,Set.mem_insert _ _⟩
  have gb : IsGreatest (candidates m d e l r) b :=
    ⟨hb,fun v hv => (le_total v b).elim id (maxb hv)⟩
  have ub : b ∈ upperBounds (values m (d*3^(l+1)) (e*3^(l+r+1))) := by
    rintro v ⟨x,y,hx,hy,rfl⟩
    rcases max_upper (l:=l) hm hd he hr x y (NNReal.coe_inj.mp hx) (NNReal.coe_inj.mp hy)
        with h|⟨ξ,η,n,z,p,h⟩
    · exact h.trans (gb.2 (Set.mem_insert _ _))
    · exact h.trans (gb.2 (Set.mem_insert_iff.mpr (.inr ⟨ξ,η,n,z,p,rfl⟩)))
  refine ⟨b,⟨?_,ub⟩,gb,bounded hb⟩
  rcases Set.mem_insert_iff.mp hb with rfl|⟨ξ,η,n,z,p,rfl⟩
  · exact baseline _ _ _
  obtain ⟨x,y,hx,hy,h⟩ := realize hm hd he hr p
  have mem : score m d e l r x y ∈ values m (d*3^(l+1)) (e*3^(l+r+1)) :=
    ⟨x,y,NNReal.coe_inj.mpr hx,NNReal.coe_inj.mpr hy,rfl⟩
  exact (le_antisymm (ub mem) h) ▸ mem


/-- The finite test and attainment of the supremum for normalized triples. -/
theorem formula {m d e k r : ℕ} (hm : ¬3∣m) (hd : ¬3∣d) (he : ¬3∣e)
    (hk : 0<k) (hr : 0<r) :
    (pairs m d e (k-1) r).Finite ∧ (candidates m d e (k-1) r).Finite ∧
    let B := sSup (values m (d*3^k) (e*3^(k+r)))
    IsGreatest (values m (d*3^k) (e*3^(k+r))) B ∧
    IsGreatest (candidates m d e (k-1) r) B ∧ B ≤ ↑(1 + 1/(3*(3:ℝ)^r) : ℝ) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨b,v,w,t⟩ := optimum (l:=l) hm hd he hr
  rw [show l.succ+r=l+r+1 by omega]
  refine ⟨finite_pairs hm hd,finite_candidates hm hd,?_⟩
  dsimp only
  rw [v.csSup_eq]
  exact ⟨v,w,by simpa only [level,Nat.cast_pow,Nat.cast_ofNat] using t⟩

end Profile
open Profile

/-- The sharpness clause of Theorem 7.1, with explicit prime-to-three parts. -/
theorem profile_sharpness (k r : ℕ) (hk : 0<k) (hr : 0<r) :
    ∃ d e : ℕ, e = 3*3^r-1 ∧ d = 1+3^r*e ∧ ¬3∣d ∧ ¬3∣e ∧
      Nat.gcd (Nat.gcd 1 (d*3^k)) (e*3^(k+r)) = 1 ∧ 6 ∣ 1*(d*3^k)*(e*3^(k+r)) ∧
      vIndex 1 = 0 ∧ vIndex (d*3^k) = k ∧ vIndex (e*3^(k+r)) = k+r ∧
      IsGreatest (values 1 (d*3^k) (e*3^(k+r))) ↑(1 + 1/(3*(3:ℝ)^r) : ℝ) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨d,e,eqe,eqd,hd,he,dv,x,y,z,p⟩ := equality l r hr (nonprime (F:=F) r hr)
  rw [show l.succ+r=l+r+1 by omega]
  refine ⟨d,e,eqe,eqd,hd,he,by simp,dv,?_,(core_aux hd _).1,(core_aux he _).1,?_⟩
  · simpa using (core_aux (a:=1) (by decide) 0).1
  obtain ⟨b,v,w,t⟩ := optimum (m:=1) (l:=l) (by decide) hd he hr
  have eq := le_antisymm t (w.2 (Set.mem_insert_iff.mpr (.inr ⟨x,y,3^r,z,p,rfl⟩)))
  rw [eq] at v
  simpa only [level,Nat.cast_pow,Nat.cast_ofNat] using v

end CKW
