import Depth
namespace TraceIndex
variable {S : Semigroup} {q g a b d i j k x y z n p w : Nat}

theorem data_simple (D : Data S q g a d b) : Simple S d :=
  (sufficiency D.qpos (data_family D)).simple

theorem removed (hm : M S y) (sm : Simple S d)
    (nd : ¬ Deep S (y+j*d)) : Atom S y := by
  refine ⟨hm,?_⟩
  intro r t hr ht he
  exact nd (depth_step ⟨r,t,0,0,hr,ht,.nil,he⟩ sm.1 j)

theorem late_form (D : Data S q g a d b) (hi : q≤i)
    (hx : BasisAt S q i x) : ∃ y j, Atom S y ∧ j≤i-q ∧ x=y+j*d := by
  obtain ⟨⟨u,v,hu,hv,ex⟩,nd⟩ := hx
  obtain ⟨m,t,hm,ht,ee⟩ := splitSum hv hi
  have sm := data_simple D
  have hq := D.qpos
  have hy := stage_inside sm (by omega : 1≤q) (Nat.le_refl q)
    (x:=u+m) ⟨_,_,hu,hm,rfl⟩
  obtain ⟨j,z,hj,hz,et⟩ := simple_sum sm ht
  have eq : x=u+m+z+j*d := by omega
  exact ⟨_,j,removed (hz _ hy) sm (j:=j) (by rwa [← eq]),hj,eq⟩

def ExceptionRule (S : Semigroup) (q b d : Nat) :=
  (¬ Deep S b → I S q b) ∧ Deep S (b+d)

theorem exception_minus (r : Minus S q a d b n) (hn : 2≤n) (hq : 2≤q)
    (sm : Simple S d) : ExceptionRule S q b d := by
  constructor
  · intro _
    apply (run_iff sm (by omega : 1≤q)).mpr
    intro j hj
    cases j with
    | zero => simpa using r.bMem
    | succ j =>
      have := Nat.mul_le_mul_right q r.pos
      rw [Nat.one_mul] at this
      rw [Nat.succ_mul,show b+(j*d+d)=n*a+j*d by have := r.eq; omega]
      exact ⟨pure_C r.layout (by omega),by have := Nat.mul_pos r.pos r.aPos; omega⟩
  exact word_depth r.aMem r.bMem sm.1 (u:=n) (v:=0) (k:=0) (by omega)
    (by simpa using r.eq)

theorem basis_shape (D : Data S q g a d b) (rule : ExceptionRule S q b d) :
    BasisAt S q i x ↔ (x=b ∧ ¬ Deep S b) ∨
      ∃ j, j≤i ∧ x=a+j*d ∧ x≠b ∧ ¬ Deep S x := by
  have p := D.progression
  have sm := data_simple D
  have hq := D.qpos
  constructor
  · intro hx
    have nd := hx.2
    by_cases xb : x=b
    · exact .inl ⟨xb,by rwa [← xb]⟩
    right
    by_cases le : i ≤ q
    · have hm := stage_inside sm (by omega : 1≤q) le hx.1
      have hat := removed hm sm (j:=0) (by simpa using nd)
      rcases (D.layout _).mp hat with ⟨j,hj,ej⟩|eb
      · have hh := (first_appearance p.witness p.step p.last (by omega : j≤q+1)).mp
          (by rwa [← ej] : BasisAt S q i (a+j*d))
        exact ⟨j,hh,ej,xb,nd⟩
      exact False.elim (xb eb)
    obtain ⟨y,j,hy,hj,he⟩ := late_form D (by omega) hx
    rcases (D.layout _).mp hy with ⟨k,hk,ek⟩|ey
    · exact ⟨k+j,by omega,by rw [Nat.add_mul]; omega,xb,nd⟩
    cases j with
    | zero => simp at he; omega
    | succ j =>
      rw [Nat.succ_mul] at he
      exact False.elim (nd (by rw [show x=b+d+j*d by omega]; exact depth_step rule.2 sm.1 j))
  rintro (⟨eq,nd⟩|⟨j,hj,ex,_,nd⟩)
  · rw [eq]; exact ⟨⟨b,0,rule.1 nd,pad .nil (by omega),rfl⟩,nd⟩
  exact ⟨by rw [ex]; exact stage_point p.witness.start p.step hj,nd⟩

def Width (S : Semigroup) (q a b d w epsilon : Nat) :=
  (∀ j, j<w → a+j*d≠b) ∧ ∀ i x, BasisAt S q i x ↔ (epsilon=1 ∧ x=b) ∨
    (InAP a d (min (i+1) w) x ∧ x≠b)

theorem minus_filtration (D : Data S q g a d b) (hn : 2 ≤ n) (eb : b+d=n*a)
    (hb : 1<b) :
    Width S q a b d (a-(d+1)/n) (if n≤d+1 then 1 else 0) := by
  have sm := data_simple D
  have r : Minus S q a d b n := ⟨by omega,D.co,eb,D.layout,
    D.progression.witness.positive,D.progression.pos⟩
  refine ⟨fun j hj => ((minus_depth r sm hn hb).mpr hj).2,?_⟩
  intro i x
  rw [basis_shape D (exception_minus r hn D.qpos sm)]
  apply or_congr
  · rw [minus_b_depth r sm]; split <;> omega
  constructor
  · rintro ⟨j,hj,rfl,ne,nd⟩
    have := (minus_depth r sm hn hb).mp ⟨nd,ne⟩
    exact ⟨⟨j,by omega,rfl⟩,ne⟩
  rintro ⟨⟨j,hj,rfl⟩,ne⟩
  exact ⟨j,by omega,rfl,ne,((minus_depth r sm hn hb).mpr (by omega : j<a-(d+1)/n)).1⟩

theorem plus_filtration (D : Data S q g a d b) (hp : 2 ≤ p)
    (eb : b=p*a+(p*q+1)*d) : Width S q a b d a 0 := by
  have sm := data_simple D
  have r : Plus S q a d b p := ⟨hp,D.co,eb,D.layout,
    D.progression.witness.positive,D.progression.pos⟩
  obtain ⟨db,cut⟩ := plus_depth r sm
  have rule : ExceptionRule S q b d := ⟨fun hn => False.elim (hn db),
    by simpa using depth_step db sm.1 1⟩
  refine ⟨fun j hj => ((cut j).mpr hj).2,?_⟩
  intro i x
  rw [basis_shape D rule]
  apply or_congr
  · simp [db]
  constructor
  · rintro ⟨j,hj,rfl,ne,nd⟩
    have := (cut j).mp ⟨nd,ne⟩
    exact ⟨⟨j,by omega,rfl⟩,ne⟩
  rintro ⟨⟨j,hj,rfl⟩,ne⟩
  exact ⟨j,by omega,rfl,ne,((cut j).mpr (by omega)).1⟩
end TraceIndex
