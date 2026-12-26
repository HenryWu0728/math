module

public import MSW.Point
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section
noncomputable section
namespace MSW

variable {a b c : ℕ}

def UniqueAtTwo (a b c : ℕ) : Prop :=
  ∀ {x y u v : PadicAlgCl 2}, Exceptional a b c x y → Normal x y →
    Exceptional a b c u v → Normal u v → values (b-a) x y = values (b-a) u v

theorem UniqueAtTwo.all (h : UniqueAtTwo a b c) {x y u v : PadicAlgCl 2}
    (p : Exceptional a b c x y) (q : Exceptional a b c u v) :
    values (b-a) x y = values (b-a) u v := by
  obtain ⟨_,_,p',hp,ep⟩ := normalize p (b-a)
  obtain ⟨_,_,q',hq,eq⟩ := normalize q (b-a)
  exact ep.symm.trans ((h p' hp q' hq).trans eq)

abbrev A := AlgebraicClosure ℚ

variable {x y : A}

theorem descend (h : UniqueAtTwo a b c) (p : Exceptional a b c x y) :
    ∃ I J K D : ℚ, Invariants (b-a) I J K D x y := by
  let f : A →ₐ[ℚ] PadicAlgCl 2 := IsAlgClosed.lift
  have fixed (g : A ≃ₐ[ℚ] A) :
      values (b-a) x y = values (b-a) (g x) (g y) := by
    have e := h.all (p.map f.toRingHom) ((p.map g.toRingEquiv.toRingHom).map f.toRingHom)
    simp only [values,Prod.mk.injEq] at e ⊢
    change _ ∧ _ ∧ _ ∧ _ at e
    refine ⟨f.injective ?_,f.injective ?_,f.injective ?_,f.injective ?_⟩ <;>
      simp only [map_add,map_mul,map_div₀,map_pow,map_one,map_sub]
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    · exact e.2.2.2
  have rat (z : A) (hz : ∀ g : A ≃ₐ[ℚ] A, g z = z) : ∃ r : ℚ, (r : A) = z := by
    obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) z).mpr hz
    exact ⟨r,by simpa using hr⟩
  let v := values (b-a) x y
  have r1 := rat v.1 (fun g ↦ by
    simp only [v,values,map_add,map_mul,map_div₀,map_pow,map_one]
    exact congrArg Prod.fst (fixed g).symm)
  have r2 := rat v.2.1 (fun g ↦ by
    simp only [v,values,map_add,map_mul,map_div₀,map_one]
    exact congrArg (fun w ↦ w.2.1) (fixed g).symm)
  have r3 := rat v.2.2.1 (fun g ↦ by
    simp only [v,values,map_add,map_mul,map_div₀,map_pow]
    exact congrArg (fun w ↦ w.2.2.1) (fixed g).symm)
  have r4 := rat v.2.2.2 (fun g ↦ by
    simp only [v,values,map_sub,map_mul,map_div₀,map_pow,map_one]
    exact congrArg (fun w ↦ w.2.2.2) (fixed g).symm)
  obtain ⟨I,hi⟩ := r1
  obtain ⟨J,hj⟩ := r2
  obtain ⟨K,hk⟩ := r3
  obtain ⟨D,hd⟩ := r4
  exact ⟨I,J,K,D,hi,hj,hk,hd⟩

theorem realize {I J K D : ℚ} (p : Exceptional a b c x y)
    (inv : Invariants (b-a) I J K D x y) : Realizations a b c I J K D := by
  have aux (F : Type) [NormedField F] [CharZero F] [IsAlgClosed F] :
      ∃ u v : F, Exceptional a b c u v ∧ Normal u v ∧ Invariants (b-a) I J K D u v := by
    let f : A →+* F := (IsAlgClosed.lift (R:=ℚ)).toRingHom
    obtain ⟨u,v,q,n,e⟩ := normalize (p.map f) (b-a)
    simp only [values, Prod.mk.injEq] at e
    refine ⟨u,v,q,n,⟨?_,?_,?_,?_⟩⟩
    · rw [e.1]
      simpa using congrArg f inv.first
    · rw [e.2.1]
      simpa using congrArg f inv.joint
    · rw [e.2.2.1]
      simpa using congrArg f inv.second
    · rw [e.2.2.2]
      simpa using congrArg f inv.diff
  constructor
  · intro l hl
    obtain ⟨u,v,q,n,i⟩ := aux (PadicAlgCl l)
    exact ⟨u,v,q.hx,q.hy,n.1,n.2,q.za,q.zb,q.zc,i⟩
  · obtain ⟨u,v,q,n,i⟩ := aux ℂ
    exact ⟨u,v,q.hx,q.hy,n.1,n.2,q.za,q.zb,i⟩
end MSW
