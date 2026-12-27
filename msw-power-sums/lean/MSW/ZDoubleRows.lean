module

public import MSW.ZDoubleLevel

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZDouble
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {x y T Z L M : R} {A B U V : k} {m d n : ℤ} {i t h j q g : ℕ}

open Double (delta uniqueRow lowDelta)

lemma Level.join (lv : Level D x y T Z m i L M) (eq : D.rd x^m+D.rd y^m=1) :
    D.Lo (D.lf ((D.rd x^m)^(2^(i+1)))*delta D L+
      D.lf ((D.rd y^m)^(2^(i+1)))*delta D M-T^(2^i)) D.e := by
  have a := lv.xl.eq
  have b := lv.yl.eq
  simp only [map_mul,map_add,D.to_co le_rfl] at a b
  apply D.same.mp
  simp only [map_mul,map_add,D.to_co le_rfl]
  rw [mul_comm _ (D.tr D.e (delta D L)),mul_comm _ (D.tr D.e (delta D M)),a,b,
    add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,← add_mul,← map_add,
    ← add_pow_expChar_pow,eq,one_pow,map_one,one_mul]

lemma Level.equalRows (lv : Level D x y T Z m i L M)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (eq : D.rd x^m+D.rd y^m=1)
    (et : D.Ex (T^(2^i)) t) (te : t+t=D.e) (low : D.Lo (delta D Z) t)
    (hu : U+V=1) (row : D.Lo (D.lf U*delta D L+D.lf V*delta D M) D.e) :
    D.Lo (delta D L) t ∧ D.Lo (delta D M) t ∧
      ¬ (D.Lo (delta D L) (t+1) ∧ D.Lo (delta D M) (t+1)) ∧
      ∀ A B : k, A+B=1 → D.Lo (D.lf A*delta D L+D.lf B*delta D M) (t+1) →
        U=A ∧ V=B := by
  have ep := D.ep
  have le : t+1 ≤ D.e := by omega
  have nlo : ¬ (D.Lo (delta D L) (t+1) ∧ D.Lo (delta D M) (t+1)) := by
    rintro ⟨l,r⟩
    have hc := ((l.left (D.lf ((D.rd x^m)^(2^(i+1))))).add (r.left (D.lf ((D.rd y^m)^(2^(i+1)))))).sub ((lv.join D eq).down le)
    exact Nat.not_succ_le_self t (et.le (hc.as_eq (by ring)))
  exact ⟨lowDelta D (pow_ne_zero _ (zpow_ne_zero _ hx)) (by omega) lv.xl low et.lo,
    lowDelta D (pow_ne_zero _ (zpow_ne_zero _ hy)) (by omega) lv.yl low et.lo,
    nlo,fun _ _ he ha => uniqueRow D hu he le (row.down le) ha nlo⟩

lemma Level.highRow [CharZero R] (lv : Level D x y T Z m i L M)
    (hx : D.rd x ≠ 0) (hy : D.rd y ≠ 0) (eq : D.rd x^m+D.rd y^m=1)
    (et : D.Ex T t) (lt : g<t*2^i) (te : t*2^i<D.e)
    (ez : D.Ex (delta D Z) g) (gp : 0<g)
    (zn : ZS x y (2^(i+1)*n)=0) (np : n≠0)
    (cc : 1+D.rd x^(2^(i+1)*n)*D.rd y^(2^(i+1)*n)=0) :
    1+D.rd x^m*D.rd y^m=0 := by
  have ts := (et.lo.pow (2^i)).down (show g+1 ≤ t*2^i by omega)
  have l := lowDelta D (pow_ne_zero _ (zpow_ne_zero _ hx)) (by omega) lv.xl ez.lo (ts.down g.le_succ)
  have r := lowDelta D (pow_ne_zero _ (zpow_ne_zero _ hy)) (by omega) lv.yl ez.lo (ts.down g.le_succ)
  have a := lv.cyline D zn cc np l r (h:=g+1) (by omega) (by omega)
  have f := ((lv.join D eq).down (show g+1 ≤ D.e by omega)).add ts
  rw [sub_add_cancel] at f
  have no : ¬ (D.Lo (delta D L) (g+1) ∧ D.Lo (delta D M) (g+1)) := by
    rintro ⟨h,_⟩
    have e := (((h.right (D.lf ((D.rd x^m)^(2^(i+1))))).sub (lv.xl.down (show g+1 ≤ D.e by omega))).sub (ts.left (D.lf ((D.rd x^m)^(2^i)))))
    exact Nat.not_succ_le_self g (ez.le (e.as_eq (by ring)))
  obtain ⟨u,v⟩ := uniqueRow D (Window.frob_one eq (i+1)) (D.zsum zn) (by omega) f a no
  rw [←u,←v,←mul_pow,←one_pow (2^(i+1)),←add_pow_expChar_pow] at cc
  exact eq_zero_of_pow_eq_zero cc

end MSW.Place.ZDouble
