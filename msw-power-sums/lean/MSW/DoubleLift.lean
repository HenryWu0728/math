module

public import MSW.DoubleSeries

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T : R} {m d t i h : ℕ}

omit [PerfectRing k 2] in
lemma evenResidue (zn : S x y (2^i*d) = 0) : D.rd x^d+D.rd y^d=1 := by
  apply (iterateFrobenius k 2 i).injective
  change (D.rd x ^ d + D.rd y ^ d)^(2^i) = (1:k)^(2^i)
  have h := Below.reduce D (x:=x) (y:=y) (a:=2^i*d) zn
  rw [Nat.mul_comm,pow_mul,pow_mul] at h
  rw [add_pow_expChar_pow,one_pow]
  grind

omit [CharP k 2] [PerfectRing k 2] in
lemma evenSquare (zn : S x y (2^(i+1)*d) = 0)
    (u : R) (hu : D.tr D.e u = D.tr D.e (S x y d)) :
    ∃ W : R, u^(2^(i+1)) = 2*W ∧ D.tr D.e W = D.tr D.e (E x y d)^(2^i) := by
  let q := 2^i*d
  have eq : D.tr D.e (u^(2^i)) = D.tr D.e (S x y q) := by
    rw [map_pow,hu]
    rw [show q=d*2^i from Nat.mul_comm ..]
    simp only [S,map_add,map_one,map_pow,add_pow_expChar_pow,one_pow,pow_mul]
  obtain ⟨w,hw⟩ := D.at_two.dvd (D.same.mp eq)
  have hs : (S x y q)^2=2*E x y q := by
    rw [show 2^(i+1)*d=q*2 by unfold q; rw [pow_succ];ring] at zn
    unfold S at *
    rw [pow_mul,pow_mul] at zn
    unfold E
    linear_combination zn
  refine ⟨E x y q+2*w*(S x y q+w),?_,?_⟩
  · rw [pow_succ,pow_mul,show u^(2^i)=S x y q+2*w by linear_combination hw]
    linear_combination hs
  · rw [show q=d*2^i from Nat.mul_comm ..]
    simp only [E,map_add,map_mul,map_pow,map_ofNat,CharTwo.two_eq_zero,zero_mul,add_zero,
      add_pow_expChar_pow,mul_pow,pow_mul]

lemma liftShape (zn : S x y (2^(i+1)*d) = 0)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d) ≠ 0)
    (ht : 0 < t) (et : D.Ex T t) {c : k} (hc : c ≠ 0)
    (hs : ∃ z, D.tr D.e (S x y d)=D.tr D.e T^h*(D.C c+D.tr D.e T*z)) :
    t*(2^(i+1)*h) = D.e ∧ ∃ Z : R, T^(2^(i+1)*h) = 2*Z ∧
      ∃ b : D.Layer D.e,
        D.tr D.e Z*D.C (c^(2^(i+1))) = D.tr D.e (E x y d)^(2^i)+D.tr D.e T^(2^(i+1))*b := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  let u := D.lf c+T*w
  have hu : D.rd u=c := by simp [u,et.lo.red ht]
  have he : D.tr D.e (T^h*u)=D.tr D.e (S x y d) := by
    rw [hz,map_mul,map_pow]
    unfold u
    rw [map_add,map_mul,D.to_co le_rfl]
    rfl
  obtain ⟨W,hW,tw⟩ := evenSquare D zn _ he
  have ew : D.Ex W 0 := by
    apply D.at_unit
    intro hw
    have hv := D.same.mp (tw.trans (map_pow (D.tr D.e) _ _).symm)
    have hh := hv.red D.ep
    rw [map_sub,hw,zero_sub,neg_eq_zero,map_pow,E,map_add,map_mul,map_add,
      map_pow,map_pow,evenResidue D zn] at hh
    apply nc
    rw [Nat.mul_comm,pow_mul,pow_mul,← mul_pow]
    have hz' : 1+D.rd x^d*D.rd y^d=0 := eq_zero_of_pow_eq_zero hh
    rw [show D.rd x^d*D.rd y^d=1 by grind,one_pow,CharTwo.add_self_eq_zero]
  have eu := D.at_unit (hu.trans_ne hc)
  rw [mul_pow,← pow_mul,Nat.mul_comm h] at hW
  have hd := (et.pow (2^(i+1)*h)).mul (eu.pow (2^(i+1)))
  rw [hW] at hd
  have hd' := hd.unique (D.at_two.mul ew)
  simp only [zero_mul,add_zero] at hd'
  obtain ⟨Z,hZ⟩ := D.at_two.dvd ((et.pow (2^(i+1)*h)).lo.down hd'.ge)
  refine ⟨hd',Z,hZ,-(D.tr D.e Z * D.tr D.e w^(2^(i+1))),?_⟩
  have hW' : Z * u^(2^(i+1)) = W := by
    apply mul_left_cancel₀ D.at_two.ne
    rw [← mul_assoc,← hZ,hW]
  rw [← tw,← hW']
  unfold u
  rw [map_mul,map_pow (D.tr D.e),map_add,map_mul,D.to_co le_rfl,add_pow_expChar_pow,mul_pow,
    map_pow D.C]
  unfold C
  ring

end MSW.Place.Double
