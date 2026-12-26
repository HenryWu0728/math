module

public import MSW.BelowCycloTools

@[expose] public section

/-! The odd base equation in cyclotomic coordinates. -/
noncomputable section
namespace MSW.Place.Cyclo
open Below
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2]
variable {x y A B P Q : R} {m n : ℕ}

structure Pair (A B : R) : Prop where
  sum : 1+A+B = 0
  sq : A^2 = B
  sq' : B^2 = A
  prod : A*B = 1
  sep : D.rd A ≠ D.rd B
  na : D.rd A ≠ 0
  nb : D.rd B ≠ 0

variable {D}

omit [CharP k 2] in
theorem Pair.swap (h : Pair D A B) : Pair D B A :=
  ⟨by linear_combination h.sum, h.sq', h.sq, by rw [mul_comm,h.prod], h.sep.symm,h.nb,h.na⟩

omit [CharP k 2] in
theorem Pair.pow (h : Pair D A B) (i : ℕ) :
    (A^(2^i) = A ∧ B^(2^i) = B) ∨ (A^(2^i) = B ∧ B^(2^i) = A) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ 2 i, pow_mul, pow_mul]
    rcases ih with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inr ⟨by rw [a,h.sq],by rw [b,h.sq']⟩
    · exact Or.inl ⟨by rw [a,h.sq'],by rw [b,h.sq]⟩

omit [CharP k 2] in
theorem Pair.pair_pow (h : Pair D A B) (i : ℕ) : Pair D (A^(2^i)) (B^(2^i)) := by
  rcases h.pow i with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]; exact h
  · rw [a,b]; exact h.swap

omit [CharP k 2] in
theorem Pair.compare (h : Pair D A B) (g : Pair D P Q) :
    (P=A ∧ Q=B) ∨ (P=B ∧ Q=A) := by
  have prod : (P-A)*(P-B) = 0 := by
    linear_combination g.sq + g.sum - P*h.sum + h.prod
  rcases mul_eq_zero.mp prod with eq|eq
  · exact Or.inl ⟨sub_eq_zero.mp eq,by linear_combination g.sum - h.sum - eq⟩
  · exact Or.inr ⟨sub_eq_zero.mp eq,by linear_combination g.sum - h.sum - eq⟩

variable (D)
theorem cyclo_pair_at (hx : (D.rd x^m)^3 = 1) (hy : (D.rd y^m)^3 = 1) (z : 1+x^m+y^m = 0) :
    Pair D (D.lf (D.rd x)^m) (D.lf (D.rd y)^m) := by
  let a := D.rd x^m
  let b := D.rd y^m
  have e : 1+a+b=0 := reduce D z
  have ca : a^3 = 1 := hx
  have cb : b^3 = 1 := hy
  have na : a ≠ 0 := by intro h; rw [h] at ca; simp at ca
  have nb : b ≠ 0 := by intro h; rw [h] at cb; simp at cb
  have sa : a ≠ 1 := by intro h; apply nb; rw [h,CharTwo.add_self_eq_zero,zero_add] at e; exact e
  have sb : b ≠ 1 := by intro h; apply na; rw [h,add_right_comm,CharTwo.add_self_eq_zero,zero_add] at e; exact e
  have a2 : a^2=b := by
    have q : 1+a+a^2=0 := (mul_eq_zero.mp (show (a-1)*(1+a+a^2)=0 by linear_combination ca)).resolve_left
      (sub_ne_zero.mpr sa)
    linear_combination q-e
  have b2 : b^2=a := by
    have q : 1+b+b^2=0 := (mul_eq_zero.mp (show (b-1)*(1+b+b^2)=0 by linear_combination cb)).resolve_left
      (sub_ne_zero.mpr sb)
    linear_combination q-e
  have ab : a*b=1 := by rw [←a2,←pow_succ',ca]
  have sep : a ≠ b := by
    intro h
    rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero] at e
    exact one_ne_zero e
  rw [← map_pow D.lf, ← map_pow D.lf]
  change Pair D (D.lf a) (D.lf b)
  refine ⟨?_, by rw [←map_pow,a2],by rw [←map_pow,b2],by rw [←map_mul,ab,map_one],
    by simpa,by simpa,by simpa⟩
  have h₃ : (D.lf a)^3=1 := by rw [←map_pow,ca,map_one]
  have ne : D.lf a ≠ 1 := by intro h; apply sa; rw [←D.rd_lf a,h,map_one]
  rw [←a2,map_pow D.lf a 2]
  exact (mul_eq_zero.mp (show (D.lf a-1)*(1+D.lf a+(D.lf a)^2)=0 by linear_combination h₃)).resolve_left
    (sub_ne_zero.mpr ne)

theorem cyclo_pair (hx : D.rd x^3 = 1) (hy : D.rd y^3 = 1) (z : 1+x^m+y^m = 0) :
    Pair D (D.lf (D.rd x)^m) (D.lf (D.rd y)^m) :=
  cyclo_pair_at D (by rw [pow_right_comm,hx,one_pow]) (by rw [pow_right_comm,hy,one_pow]) z

structure Base (x y : R) (m : ℕ) where
  u : R
  v : R
  A : R
  B : R
  T : R
  t : ℕ
  om : Odd m
  pair : Pair D A B
  ru : D.rd u = 1
  rv : D.rd v = 1
  ex : x = D.lf (D.rd x)*u
  ey : y = D.lf (D.rd y)*v
  a : D.lf (D.rd x)^m = A
  b : D.lf (D.rd y)^m = B
  tx : x^m = A+T
  ty : y^m = B-T
  xu : u^m = 1+B*T
  yv : v^m = 1-A*T
  tp : 0 < t
  et : D.Ex T t

omit [CharP k 2] in
theorem nonzero {a : k} (h : a^3 = 1) : a ≠ 0 := by
  intro h'
  rw [h'] at h
  simp at h

theorem base_at (om : Odd m) (cx : (D.rd x^m)^3 = 1) (cy : (D.rd y^m)^3 = 1) (z : 1+x^m+y^m = 0)
    (nt : x^m-D.lf (D.rd x)^m ≠ 0) : Nonempty (Base D x y m) := by
  have mp : m ≠ 0 := by rw [Nat.odd_iff] at om; omega
  have xx : D.rd x ≠ 0 := by intro h;apply nonzero cx;rw [h,zero_pow mp]
  have yy : D.rd y ≠ 0 := by intro h;apply nonzero cy;rw [h,zero_pow mp]
  obtain ⟨z₁,u₁,x₁⟩ := parameter D xx
  obtain ⟨z₂,u₂,x₂⟩ := parameter D yy
  let A := D.lf (D.rd x)^m
  let B := D.lf (D.rd y)^m
  let T := x^m-A
  have ra : Pair D A B := cyclo_pair_at D cx cy z
  have tx : x^m = A+T := by unfold T; ring
  have ty : y^m = B-T := by linear_combination z-tx-ra.sum
  have ep : T ≠ 0 := nt
  obtain ⟨t,et⟩ := D.at_some ep
  have tp : 0<t := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at et
    obtain ⟨w,rw,ew⟩ := et
    have rt : D.rd T = 0 := by simp [T,A]
    rw [ew,pow_zero,one_mul] at rt
    exact rw rt
  refine ⟨⟨1+z₁,1+z₂,A,B,T,t,om,ra,by simp [u₁],by simp [u₂],x₁,x₂,
    rfl,rfl,tx,ty,?_,?_,tp,et⟩⟩
  · apply mul_left_cancel₀ ((D.un _).mp ra.na).ne_zero
    rw [show A*(1+z₁)^m = x^m from by rw [x₁,mul_pow]]
    linear_combination tx - T*ra.prod
  · apply mul_left_cancel₀ ((D.un _).mp ra.nb).ne_zero
    rw [show B*(1+z₂)^m = y^m from by rw [x₂,mul_pow]]
    linear_combination ty + T*ra.prod

theorem base (om : Odd m) (cx : D.rd x^3 = 1) (cy : D.rd y^3 = 1) (z : 1+x^m+y^m = 0)
    (nt : ∀ n : ℕ, 0 < n → x^n=1 → y^n=1 → False) : Nonempty (Base D x y m) := by
  apply base_at D om (by rw [pow_right_comm,cx,one_pow]) (by rw [pow_right_comm,cy,one_pow]) z
  intro h
  have tx := sub_eq_zero.mp h
  have ra := cyclo_pair D cx cy z
  have ty : y^m = D.lf (D.rd y)^m := by linear_combination z-tx-ra.sum
  apply nt (m*3) (Nat.mul_pos (Nat.pos_of_ne_zero (by rw [Nat.odd_iff] at om; omega)) (by decide))
  · rw [pow_mul,tx,pow_succ,ra.sq,mul_comm,ra.prod]
  · rw [pow_mul,ty,pow_succ,ra.sq',ra.prod]

end MSW.Place.Cyclo
