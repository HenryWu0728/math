module

public import MSW.DoubleContact
public import MSW.BelowCycloLow
public import MSW.OddDigits

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T Z W : R} {m d i t h j n g : ℕ}

omit [CharP k 2] [PerfectRing k 2] in
lemma frobeniusExact (et : D.Ex (x-D.lf (D.rd x)) t) (ht : t*2^i < D.e) :
    D.Ex (x^(2^i)-D.lf (D.rd (x^(2^i)))) (t*2^i) := by
  apply (et.pow _).of_tr _ ht
  rw [map_pow D.rd,map_pow D.lf,map_pow,map_sub,sub_pow_expChar_pow,map_sub,map_pow,map_pow]

lemma lowPair (hm : Odd m) (hd : Odd d)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : S x y m=0)
    (zn : S x y (2^i*d)=0) (ht : 0<t)
    (ex : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (lt : t*2^i < D.e) : D.rd x^d=D.rd x^m ∧ D.rd y^d=D.rd y^m := by
  have h := localData D hm hx hy ex ey zm (evenResidue D zn)
  have h₁ : D.rd x^d=D.rd x^m := by
    by_contra ne
    obtain ⟨c,hc,z,hz⟩ := h.transverse hd ne
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
    let T := x^m-D.lf (D.rd x^m)
    have e : D.Ex T t := D.odd_ex hm hx ex
    have u : D.rd (D.lf c+T*w) ≠ 0 := by simp [e.lo.red ht,hc]
    have eq : D.tr D.e (T*(D.lf c+T*w)) = D.tr D.e (S x y d) := by
      rw [S,map_add,map_add,map_one,hz,map_mul,map_add,map_mul,D.to_co le_rfl]
      rfl
    have hh : D.tr D.e ((T*(D.lf c+T*w))^(2^i)) = 0 := by
      rw [map_pow,eq,← map_zero (D.tr D.e),← zn]
      rw [Nat.mul_comm]
      simp only [S,map_add,map_one,map_pow,add_pow_expChar_pow,one_pow,pow_mul]
    exact lt.not_ge (((e.scale_right u).pow _).le (D.vanish.mp hh))
  have hh := h.uv
  rw [h₁] at hh
  exact ⟨h₁,add_left_cancel (hh.trans h.ab.symm)⟩

omit [PerfectRing k 2] in
lemma cycloUp {A B : k} (r : A^(2^j*n)*B^(2^j*n)=1) : A^n*B^n=1 := by
  apply (iterateFrobenius k 2 j).injective
  change (A^n*B^n)^(2^j)=(1:k)^(2^j)
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm _ (2^j),r,one_pow]

lemma mixedLow (hm : Odd m) (hn : Odd n) (jp : 0<j)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (zm : S x y m=0)
    (zn : S x y (2^j*n)=0) (ht : 0<t)
    (ex : D.Ex (x-D.lf (D.rd x)) t) (ey : D.Ex (y-D.lf (D.rd y)) t)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0)
    (cc : 1+D.rd x^(2^j*n)*D.rd y^(2^j*n)=0)
    (H : Contact D x y m d i t h Z) (lt : t*2^j < D.e) : False := by
  obtain ⟨a,b⟩ := lowPair D hm hn hx hy zm zn ht ex ey lt
  have c := cycloUp (show D.rd x^(2^j*n)*D.rd y^(2^j*n)=1 by grind)
  rw [a,b] at c
  have h1 : h=1 := by
    have hp := H.pos
    by_contra e
    obtain ⟨r,s⟩ := H.agree (by omega)
    apply nc
    rw [Nat.mul_comm,pow_mul,pow_mul,r,s,← mul_pow,c,one_pow,CharTwo.add_self_eq_zero]
  have dep := H.depth
  rw [h1,mul_one] at dep
  have ji : j < i+1 := by
    by_contra! e
    exact lt.not_ge (by rw [← dep]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e))
  obtain ⟨cm,dm,_⟩ := D.odd_cube (D.odd_sum zm) (by rw [c,CharTwo.add_self_eq_zero])
  obtain ⟨cn,dn,_⟩ := D.odd_cube (D.odd_sum zn) cc
  exact Cyclo.no_dyadic D hm hn jp ji cm dm cn dn zm zn (D.odd_ex hm hx ex) dep

omit [CharP k 2] [PerfectRing k 2] in
lemma unequal (ht : 0<t) (H : Contact D x y m d i t h Z)
    (G : Contact D x y m n j t g W) (lt : i < j) : False := by
  have e := Nat.eq_of_mul_eq_mul_left ht (H.depth.trans G.depth.symm)
  have l : 2^i < 2^j := Nat.pow_lt_pow_right (by decide) lt
  have l' : 2^(i+1)<2^(j+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh : 1<h := by
    have hg := Nat.le_mul_of_pos_right (2^(j+1)) G.pos
    have hp := H.pos
    by_contra! h'
    rw [show h=1 by omega,mul_one] at e
    omega
  have he : Z=W := by
    apply mul_left_cancel₀ D.at_two.ne
    rw [← H.eq,e,G.eq]
  subst W
  exact (Nat.mul_lt_mul_of_pos_left l ht).not_ge ((H.exact hh).le G.low)

end MSW.Place.Double
