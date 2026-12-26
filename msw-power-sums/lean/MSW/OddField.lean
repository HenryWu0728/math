module

public import MSW.OddExpansion

@[expose] public section

/-! Residue-field consequences of the first carry and the repeated pair. -/
noncomputable section
namespace MSW.Place
variable {k : Type*} [Field k] [CharP k 2]

def OddQ (l m p : k) : Prop := (p*l+(1+p)*m)^2 = 1+p*(1+p)

theorem OddQ.two_roots {l m p q r : k}
    (hp : OddQ l m p) (hq : OddQ l m q) (hr : OddQ l m r) (pq : p ≠ q) :
    r = p ∨ r = q := by
  unfold OddQ at *
  have factor : ∀ x : k, (x*l+(1+x)*m)^2 = 1+x*(1+x) → x ≠ p →
       (1+l^2+m^2)*(x+p) = 1 := by
    intro x hx ne
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    grind
  by_cases rp : r=p
  · exact Or.inl rp
  right
  have a := factor r hr rp
  have b := factor q hq pq.symm
  have n : 1+l^2+m^2 ≠ 0 := by intro h; rw [h,zero_mul] at a; exact zero_ne_one a
  exact add_right_cancel (mul_left_cancel₀ n (a.trans b.symm))

private theorem odd_algebra {p q l m : k} (pq : p+q=1) (pn : p ≠ 0) (qn : q ≠ 0)
    (e : (p^2*l+q^2*m)^2 = 1+p^2*q^2)
    (k0 : p^2*(l+l^2)+q^2*(m+m^2)=0) :
    OddQ l m p ∧ p^2*(l+l^2)^2+q^2*(m+m^2)^2=1+p*q := by
  have f : p^2*l+q^2*m = 1+p*q := by
    apply (frobenius k 2).injective
    change (p^2*l+q^2*m) ^ 2 = (1+p*q) ^ 2
    grind
  have g : p^2*l^2+q^2*m^2 = 1+p*q := by grind
  have h : p*l^2+q*m^2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero pn qn)
    have a : p^2*q^2*(l^2+m^2) = p*q*(1+p*q) := by grind
    grind
  constructor
  · unfold OddQ
    grind
  · have : (p*(l+l^2)+q*(m+m^2)) = p*l+q*m := by grind
    rw [←mul_pow,←mul_pow,←add_pow_expChar,this]
    grind

theorem odd_pair {R : Type*} [CommRing R] [IsDomain R] (D : Place R k)
    {p q l : k} {L M : R} (pq : p+q=1) (pn : p ≠ 0) (qn : q ≠ 0)
    (e : OddQ (D.rd L) (D.rd M) (p^2))
    (f : OddQ (D.rd L) (D.rd M) l) (ne : l ≠ p^2)
    (k0 : D.rd (oddK (D.lf p) (D.lf q) L M) = 0) :
    l = p ∧ D.rd (oddJ (D.lf p) (D.lf q) L M) = 1+p*q := by
  have qp : q^2 = 1+p^2 := by grind
  have e' := e
  unfold OddQ at e'
  rw [←qp] at e'
  simp only [oddK,oddJ,H,map_add,map_mul,map_pow,map_one,map_ofNat,rd_lf,
    CharTwo.two_eq_zero,zero_mul,add_zero,one_mul] at k0 ⊢
  obtain ⟨a,b⟩ := odd_algebra pq pn qn e' k0
  have pn2 : p^2 ≠ p := by
    intro he
    exact mul_ne_zero pn qn (by grind)
  exact ⟨(e.two_roots a f pn2).resolve_left ne,b⟩

theorem odd_seven {p q : k} (pq : p+q=1) (e : (p*q)^2 = (1+p*q)^3) :
    p^7=1 ∧ q^7=1 := by
  constructor <;> grind

end MSW.Place
