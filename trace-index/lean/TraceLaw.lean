import Saturation
namespace TraceIndex
variable {S : Semigroup} {q g a b d i j k w u x y n p : Nat}

theorem obtain_data (hq : 2≤q) (f : Family S q a d b) : ∃ g, Data S q g a d b := by
  obtain ⟨⟨G,nd,lg,mem⟩,idx⟩ := (four_families S hq).mpr ⟨a,d,b,f⟩
  obtain ⟨g,a',d',b',D⟩ := necessity idx hq (G:=G) ⟨nd,mem⟩ lg
  obtain ⟨rfl,rfl,rfl⟩ := parameters_unique hq f (data_family D)
  exact ⟨g,D⟩

structure TraceLaw (S : Semigroup) (q a b d w u : Nat) : Prop where
  width : Width S q a b d w u
  large : q+1<w
  dim : ∀ i, Count (BasisAt S q i) (min (i+1) w+u)
  loss : Count (fun x => Atom S x ∧ Deep S x) (1-u)
  full : ∀ i, (∀ x, Stage S q i x ↔ Extended S x) ↔ w-1≤i

theorem Width.law (hw : Width S q a b d w u) (D : Data S q g a d b) (hu : u≤1) :
    TraceLaw S q a b d w u :=
  ⟨hw,hw.large D,hw.count D.progression.pos hu,hw.loss D hu,fun _ => hw.saturated D⟩

def eps (n d : Nat) : Nat := if n≤d+1 then 1 else 0

/-- Corollary 4.4 in the monomial basis, with all nonnegative degrees. -/
theorem corollary_4_4 (hq : 2≤q) (dp : 0<d) (co : Nat.gcd a d=1)
    (gen : Generated S q a d b) :
    (∀ n h s, 2 ≤ n → 2 ≤ h → 1 ≤ s → b+d=n*a →
      h+d=n*(s+1) → a=(h-1)*q+s+3 → TraceLaw S q a b d (a-(d+1)/n) (eps n d)) ∧
    (∀ n h, 2 ≤ n → 2 ≤ h → b+d=n*a → h+d+1=2*n →
      a=(h-1)*q+4 → TraceLaw S q a b d (a-eps n d) (eps n d)) ∧
    (∀ p, 2 ≤ p → b=p*a+(p*q+1)*d → (a=2*((p-1)*q+2) ∨
      ∃ L, 1 ≤ L ∧ a=L*(p*q+1)+(p-1)*q+3) → TraceLaw S q a b d a 0) := by
  refine ⟨?_,?_,?_⟩
  · intro n h s hn hh hs eb he ea
    obtain ⟨g,D⟩ := obtain_data hq (show Family S q a d b from
      ⟨dp,co,.A hn hh hs eb he ea,gen⟩)
    have le := Nat.mul_le_mul_left n (show s+1+1 ≤ a by omega)
    rw [Nat.mul_succ] at le
    exact (minus_filtration D hn eb (by omega)).law D (by split <;> omega)
  · intro n h hn hh eb he ea
    obtain ⟨g,D⟩ := obtain_data hq (show Family S q a d b from
      ⟨dp,co,.B hn hh eb he ea,gen⟩)
    have le := Nat.mul_le_mul_left n (show 2 ≤ a by omega)
    rw [Nat.mul_two] at le
    have eq : (d+1)/n=eps n d := by
      unfold eps
      split
      · exact div_unique (by omega) (by rw [Nat.one_mul]; omega) (by omega)
      exact Nat.div_eq_of_lt (by omega)
    rw [show a-eps n d=a-(d+1)/n by omega]
    exact (minus_filtration D hn eb (by omega)).law D (by split <;> omega)
  intro p hp eb ea
  have pr : Parameters q a d b := by
    rcases ea with hc|⟨L,hl,hd⟩
    · exact .C hp eb hc
    exact .D hp hl eb hd
  obtain ⟨g,D⟩ := obtain_data hq (show Family S q a d b from ⟨dp,co,pr,gen⟩)
  exact (plus_filtration D hp eb).law D (by omega)

end TraceIndex
