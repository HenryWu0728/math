module

public import MSW.BelowCycloDeep

@[expose] public section

noncomputable section
namespace MSW.Place.Cyclo
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} [CharP k 2] [CharZero R]
variable {u v A B P Q : R} {m n : ℕ}

theorem double_high_any (ab : Pair D A B) (pq : Pair D P Q)
    (ru : D.rd u=0) (rv : D.rd v=0) (mp : 0<m) (mn : m<n)
    (e : 1+A*(1+2*u)^m+B*(1+2*v)^m=0)
    (e' : 1+P*(1+2*u)^n+Q*(1+2*v)^n=0) :
    ∃ j : ℕ, 0<j ∧ (1+2*u)^j=1 ∧ (1+2*v)^j=1 := by
  rcases ab.compare pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact double_high ab ru rv mp mn e e'
  obtain ⟨C,F,_,_,r⟩ := raw ab mp e
  obtain ⟨G,H,_,_,s⟩ := raw pq (mp.trans mn) e'
  let a := Q*(1+u*C)
  let b := P*(1+v*F)
  let c := P*(1+u*G)
  let d := Q*(1+v*H)
  have un : a*d-b*c ≠ 0 := by
    apply IsUnit.ne_zero
    apply (D.un _).mp
    unfold a b c d
    simp only [map_sub,map_add,map_mul,map_one,ru,rv,zero_mul,add_zero,mul_one,
      ←sq,←map_pow, ab.sq,ab.sq']
    exact sub_ne_zero.mpr ab.sep.symm
  have uz : u=0 := by
    apply mul_left_cancel₀ un
    unfold a b c d
    linear_combination Q*(1+v*H)*r - P*(1+v*F)*s
  have vz : v=0 := by
    apply mul_left_cancel₀ un
    unfold a b c d
    linear_combination Q*(1+u*C)*s - P*(1+u*G)*r
  exact ⟨1,by decide,by simp [uz],by simp [vz]⟩

end MSW.Place.Cyclo
