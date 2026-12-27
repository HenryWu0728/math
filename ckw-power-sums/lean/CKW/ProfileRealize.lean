module

public import CKW.ProfileLift
public import CKW.ProfileBridge
public import CKW.ProfileD
public import CKW.ProfileEntry

@[expose] public section
noncomputable section
namespace CKW.Profile
open scoped NNReal

/-- A root of unity of order prime to 3 is the multiplicative lift of
its residue. The geometric sum is nonzero already after reduction. -/
private theorem torsion_eq {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 3]
    (D : Place R k) {x : R} (h : ∃ n : ℕ, ¬3∣n ∧ x^n=1) : D.lf (D.rd x) = x := by
  obtain ⟨n,hn,he⟩ := h
  have hx : D.rd x ≠ 0 := by
    intro e
    have hh := congrArg D.rd he
    rw [map_pow,map_one,e,zero_pow (by omega)] at hh
    exact zero_ne_one hh
  have hu : IsUnit (∑ i ∈ Finset.range n, D.lf (D.rd x)^i*x^(n-1-i)) := by
    rw [← D.un]
    simp only [map_sum,map_mul,map_pow,D.rd_lf,geom_sum₂_self]
    exact mul_ne_zero (mt (CharP.cast_eq_zero_iff k 3 _).mp hn) (pow_ne_zero _ hx)
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hu.ne_zero
  rw [geom_sum₂_mul,← map_pow,← map_pow,he,map_one,map_one,sub_self,mul_zero]

private theorem excess_eq {n e h : ℕ} (ep : 0<e) (eH : e=(3*h)*n) :
    1+1/(3*(h:ℝ)) = ↑(e+n:ℕ)/(e:ℝ) := by
  have hp : 0<h := by by_contra! h';simp [show h=0 by omega] at eH;omega
  have hE : (e:ℝ) = (3*h)*n := by exact_mod_cast eH
  push_cast
  field_simp
  linarith

/-- Each retained pair of residues lifts to a pair realizing the depth
specified by its entry. -/
theorem realize {m d e l r h : ℕ} {ξ η z : F}
    (hm : ¬3∣m) (hd : ¬3∣d) (he : ¬3∣e) (hr : 0<r)
    (p : Entry m d e l r ξ η h z) :
    ∃ x y : K₃, ‖x‖₊=1 ∧ ‖y‖₊=1 ∧ ↑(1+1/(3*(h:ℝ)) : ℝ) ≤
      min (v3 (S x y m)) (min (v3 (S x y (d*3^(l+1)))) (v3 (S x y (e*3^(l+r+1))))) := by
  have hp := p.pos
  obtain ⟨a,b,c,w,ra,rb,rc,rw',hab,eq,tc,tw⟩ :=
    lift_pair hm (show 0<h*3^(l+1) by positivity) p.nx p.ny (p.nz hd) p.sm
  refine ⟨a,b,(rd_ne _).mp (ra.symm ▸ p.nx),(rd_ne _).mp (rb.symm ▸ p.ny),?_⟩
  apply finite_stage a b c w
  intro R k _ _ _ _ _ _ _ D i j br x y u v ex ey eu ev
  have rx : j (D.rd x) = ξ := by rw [←br.comm,ex,ra]
  have ry : j (D.rd y) = η := by rw [←br.comm,ey,rb]
  have ru : D.rd u = D.rd x ^ m := by
    apply j.injective
    rw [map_pow,rx,←br.comm,eu,rc]
  have rv : j (D.rd v) = z := by rw [←br.comm,ev,rw']
  have q : Entry m d e l r (D.rd x) (D.rd y) h (D.rd v) := by
    apply Entry.comap j
    rw [rx,ry,rv]
    exact p
  have B : Base D x y m := by
    refine ⟨q.nx,q.ny,hm,br.inj ?_⟩
    rw [S,map_add,map_add,map_one,map_pow,map_pow,map_zero,ex,ey]
    exact hab
  have ht (t : R) (ht : ∃ n : ℕ, ¬3∣n ∧ i t^n=1) : D.lf (D.rd t) = t := by
    obtain ⟨n,hn,et⟩ := ht
    exact torsion_eq D ⟨n,hn,br.inj (by rw [map_pow,et,map_one])⟩
  have ht' : B.chart.T^(h*3^(l+1))=3*D.lf (D.rd v) := by
    change (x^m - D.lf (D.rd x ^ m))^(h*3^(l+1))=_
    rw [←ru,ht u (by rw [eu];exact tc),ht v (by rw [ev];exact tw)]
    apply br.inj
    rw [map_pow,map_sub,map_pow,map_mul,map_ofNat,ex,eu,ev,eq]
  obtain ⟨n,eH,zd,ze⟩ := lower B hd he hr q (q.nz hd) ht'
  have good (b' : ℕ) (hb : D.Lo (S x y b') (D.e+n)) :
      ↑(1+1/(3*(h:ℝ)) : ℝ) ≤ v3 (S (a:K₃) (b:K₃) b') := by
    have hval := (br.depth _ _).mpr hb
    rw [excess_eq D.ep eH]
    simp only [S,map_add,map_one,map_pow,RingHom.comp_apply,ex,ey] at hval
    exact hval
  exact le_min (good _ (by rw [B.hz]; exact D.lzero _)) (le_min (good _ zd) (good _ ze))

end CKW.Profile
