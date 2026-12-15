import Std

/-!
# The first missing exponent
Selected numerical-semigroup results of §§2.1–2.2 of Zhuoheng Wu, *Canonical powers one
step below the extremal trace index* (12 December 2026).

All exponents are natural. A Frobenius gap is explicit, so H = ℕ is
excluded. The argument is entirely on the exponent side.
-/

namespace TraceIndex

structure Semigroup where
  H : Nat → Prop
  zero : H 0
  add : ∀ {x y}, H x → H y → H (x + y)
  F : Nat
  gap : ¬ H F
  conductor : ∀ x, F < x → H x

variable (S : Semigroup)

def M (x : Nat) := S.H x ∧ 0 < x

def Atom (x : Nat) :=
  M S x ∧ ∀ u v, M S u → M S v → x ≠ u + v

def Atoms (G : List Nat) :=
  G.Nodup ∧ ∀ x, x ∈ G ↔ Atom S x

def PF (f : Nat) :=
  ¬ S.H f ∧ ∀ x, M S x → S.H (f + x)

def B (d : Nat) := ∃ f, PF S f ∧ f + d = S.F

theorem zero_B : B S 0 := by
  exact ⟨S.F, ⟨S.gap, fun x hx => S.conductor _ (by have := hx.2; omega)⟩, rfl⟩

theorem step_gap {d} (hd : B S d) (h : 0 < d) : ¬ S.H d := by
  obtain ⟨f, hf, heq⟩ := hd
  intro hmem
  have hh := hf.2 d ⟨hmem, h⟩
  rw [heq] at hh
  exact S.gap hh

/-- Exactly n terms, with repetitions allowed. -/
inductive SumB : Nat → Nat → Prop
  | nil : SumB 0 0
  | cons {n s d} : B S d → SumB n s → SumB (n+1) (d+s)

variable {S} {n m i j q a g d u v x y z s : Nat}

theorem join (hu : SumB S n u) (hv : SumB S m v) : SumB S (n+m) (u+v) := by
  induction hu with
  | nil => simpa using hv
  | cons hd _ ih =>
    rw [Nat.succ_add, Nat.add_assoc]
    exact .cons hd ih

theorem splitSum (hs : SumB S n s) (hi : i ≤ n) :
    ∃ u v, SumB S i u ∧ SumB S (n-i) v ∧ s = u+v := by
  induction i generalizing n s with
  | zero => exact ⟨0, s, .nil, hs, by omega⟩
  | succ i ih =>
    cases hs with
    | nil => omega
    | @cons n t b hb ht =>
      obtain ⟨u,v,hu,hv,h⟩ := ih ht (by omega)
      exact ⟨b+u, v, .cons hb hu, by simpa using hv, by omega⟩

theorem repeatStep (hd : B S d) (n : Nat) : SumB S n (n*d) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact .nil
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*d) d]
    exact .cons hd ih

theorem pad (hs : SumB S n s) (h : n ≤ m) : SumB S m s := by
  have hh := join hs (repeatStep (zero_B S) (m-n))
  rw [Nat.mul_zero, Nat.add_zero, show n+(m-n)=m by omega] at hh
  exact hh

def I (S : Semigroup) (n a : Nat) := S.H a ∧ ∀ t, SumB S n t → S.H (a+t)
def T (S : Semigroup) (n x : Nat) :=
  ∃ a t, I S n a ∧ SumB S n t ∧ x = a+t
def Covers (S : Semigroup) (n : Nat) := ∀ x, M S x → T S n x
def Index (S : Semigroup) (q : Nat) := Covers S q ∧ ¬ Covers S (q+1)

theorem trace_anti (hi : i ≤ j) (ht : T S j x) : T S i x := by
  obtain ⟨a,t,ha,ht,rfl⟩ := ht
  obtain ⟨u,v,hu,hv,rfl⟩ := splitSum ht hi
  refine ⟨a+v,u,⟨ha.2 v (pad hv (by omega)), ?_⟩,hu,by omega⟩
  intro w hw
  rw [Nat.add_assoc]
  apply ha.2
  exact pad (join hv hw) (by omega)

theorem index_iff : Index S q ↔ ∀ n, Covers S n ↔ n ≤ q := by
  constructor
  · rintro ⟨hc,hn⟩ n
    constructor
    · intro h
      by_cases hle : n ≤ q
      · exact hle
      exact False.elim (hn (fun x hx => trace_anti (by omega) (h x hx)))
    · exact fun h x hx => trace_anti h (hc x hx)
  · intro h
    exact ⟨(h q).2 (by omega), fun h' => by have := (h _).1 h'; omega⟩

def Escape (S : Semigroup) (g : Nat) :=
  ¬ S.H g ∧ ∃ x d, M S x ∧ B S d ∧ g = x+d

def First (S : Semigroup) (g : Nat) :=
  Escape S g ∧ ∀ x, Escape S x → g ≤ x

theorem least {P : Nat → Prop} (hx : P x) : ∃ g, P g ∧ ∀ y, P y → g ≤ y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : ∃ y, y < x ∧ P y
    · obtain ⟨y,hy,hpy⟩ := h
      exact ih y hy hpy
    · exact ⟨x,hx,fun y hy => Nat.le_of_not_gt (fun hlt => h ⟨y,hlt,hy⟩)⟩

theorem first_exists (idx : Index S q) : ∃ g, First S g := by
  by_cases he : ∃ g, Escape S g
  · obtain ⟨g,hg⟩ := he
    exact least hg
  exfalso
  apply idx.2
  intro x hx
  refine ⟨x,0,⟨hx.1,?_⟩,pad .nil (Nat.zero_le _),rfl⟩
  intro t ht
  suffices ∀ n s, SumB S n s → M S (x+s) from (this _ _ ht).1
  intro n s hs
  induction hs with
  | nil => exact hx
  | @cons _ t d hd _ ih =>
    have hpos := hx.2
    exact ⟨Classical.byContradiction (fun h =>
      he ⟨_,h,x+t,d,ih,hd,by omega⟩),by omega⟩

/-- A representation with no shorter completion in q steps. -/
structure Witness (S : Semigroup) (q g a : Nat) : Prop where
  first : First S g
  start : I S q a
  positive : 0 < a
  finish : ∃ t, SumB S (q+1) t ∧ g = a+t

theorem witness_exists (idx : Index S q) (hq : 1 ≤ q) :
    ∃ g a, Witness S q g a := by
  obtain ⟨g,hg⟩ := first_exists idx
  obtain ⟨x,d,hx,hd,h⟩ := hg.1.2
  obtain ⟨a,t,ha,ht,rfl⟩ := idx.1 x hx
  have hpos : 0 < d := by
    by_cases hz : d = 0
    · exact False.elim (hg.1.1 (by rw [h,hz,Nat.add_zero]; exact hx.1))
    omega
  refine ⟨g,a,hg,ha,?_,d+t,.cons hd ht,by omega⟩
  have had := ha.2 d (pad (.cons hd .nil) hq)
  by_cases hz : a = 0
  · rw [hz,Nat.zero_add] at had
    exact False.elim (step_gap S hd hpos had)
  omega

/-- Exponents of m² S, with an arbitrary number of canonical steps. -/
def Deep (S : Semigroup) (x : Nat) :=
  ∃ u v n t, M S u ∧ M S v ∧ SumB S n t ∧ x = u+v+t

theorem first_not_deep (hg : First S g) : ¬ Deep S g := by
  rintro ⟨u,v,n,t,hu,hv,ht,h⟩
  have keep : ∀ i s, SumB S i s → u+s < g → M S (u+s) := by
    intro i s hs
    induction hs with
    | nil => exact fun _ => hu
    | @cons _ w b hb _ ih =>
      intro hlt
      have hw := ih (by omega)
      have hp := hu.2
      exact ⟨Classical.byContradiction (fun hout =>
        Nat.not_le_of_gt hlt (hg.2 _ ⟨hout,u+w,b,hw,hb,by omega⟩)),by omega⟩
  have hp := hv.2
  have hu' := keep n t ht (by omega)
  apply hg.1.1
  rw [show g = u+t+v by omega]
  exact S.add hu'.1 hv.1

/-- x is a partial sum with its start included. The unused steps
are part of the certificate. Thus all permutations are covered. -/
def Layer (S : Semigroup) (q g a i x : Nat) :=
  ∃ u v, SumB S i u ∧ SumB S (q+1-i) v ∧ x = a+u ∧ g = x+v

theorem layer_survives (w : Witness S q g a) (hx : Layer S q g a i x) :
    ¬ Deep S x := by
  obtain ⟨u,v,_,hv,_,h⟩ := hx
  rintro ⟨p,r,n,t,hp,hr,ht,he⟩
  exact first_not_deep w.first ⟨p,r,_,_,hp,hr,join ht hv,by omega⟩

theorem layer_atom (w : Witness S q g a) (hi : i ≤ q)
    (hx : Layer S q g a i x) : Atom S x := by
  have h := layer_survives w hx
  obtain ⟨u,v,hu,_,rfl,_⟩ := hx
  have hp := w.positive
  exact ⟨⟨w.start.2 _ (pad hu hi), by omega⟩,fun p r hp' hr he =>
    h ⟨p,r,0,0,hp',hr,.nil,he⟩⟩

/-- Even a different start in I_q cannot reach the same point sooner. -/
theorem no_shortcut (w : Witness S q g a) (hx : Layer S q g a i x)
    (hj : j < i) (ha : I S q y) (hu : SumB S j u) (he : x = y+u)
    (hi : i ≤ q+1) : False := by
  obtain ⟨_,v,_,hv,_,h⟩ := hx
  have hh := ha.2 _ (pad (join hu hv) (by omega))
  exact w.first.1.1 (by rw [show g = y+(u+v) by omega]; exact hh)

theorem separate (w : Witness S q g a) (hi : i ≤ q+1)
    (hx : Layer S q g a i x) (hy : Layer S q g a j x) (hj : j < i) : False := by
  obtain ⟨u,_,hu,_,he,_⟩ := hy
  exact no_shortcut w hx hj w.start hu he hi

theorem first_layer (w : Witness S q g a) : Layer S q g a 0 a := by
  obtain ⟨t,ht,h⟩ := w.finish
  exact ⟨0,t,.nil,ht,rfl,h⟩

theorem step_positive (w : Witness S q g a) (ht : SumB S q s)
    (he : g = a + (d+s)) : 0 < d := by
  by_cases hz : d = 0
  · exact False.elim (w.first.1.1 (by rw [he,hz,Nat.zero_add]; exact w.start.2 _ ht))
  omega

/-- Counting disjoint layers by removing two distinct witnesses from
the ambient enumeration at each positive level. -/
private theorem countPairs (L : Nat → Nat → Prop)
    (base : L 0 a) (pairs : ∀ i, i < q →
      ∃ x y, L (i+1) x ∧ L (i+1) y ∧ x ≠ y)
    (sep : ∀ i j x, i ≤ q → j < i → L i x → L j x → False)
    (n : Nat) (hn : n ≤ q) (G : List Nat)
    (inc : ∀ i x, i ≤ n → L i x → x ∈ G) : 2*n+1 ≤ G.length := by
  induction n generalizing G with
  | zero =>
    have ha := inc _ _ (Nat.le_refl _) base
    cases G with
    | nil => simp at ha
    | cons => simp
  | succ n ih =>
    obtain ⟨x,y,hx,hy,hne⟩ := pairs n hn
    have mx := inc _ _ (Nat.le_refl _) hx
    have my := (List.mem_erase_of_ne (Ne.symm hne)).2 (inc _ _ (Nat.le_refl _) hy)
    have sub : ∀ i z, i ≤ n → L i z → z ∈ (G.erase x).erase y := by
      intro i z hi hz
      have nx : z ≠ x := fun h => sep _ _ x hn (by omega) hx (h ▸ hz)
      have ny : z ≠ y := fun h => sep _ _ y hn (by omega) hy (h ▸ hz)
      exact (List.mem_erase_of_ne ny).2 ((List.mem_erase_of_ne nx).2
        (inc i z (by omega) hz))
    have smaller := ih (by omega) _ sub
    rw [List.length_erase_of_mem my,List.length_erase_of_mem mx] at smaller
    omega

variable {G : List Nat}

/-- Two different steps force two points at each nonzero proper level. -/
theorem mixed_bound (w : Witness S q g a) (hG : Atoms S G)
    {b t k : Nat} (hk : q = k+1) (hd : B S d) (hb : B S b) (hne : d ≠ b)
    (ht : SumB S k t) (he : g = a + (d+(b+t))) : 2*q+1 ≤ G.length := by
  apply countPairs (Layer S q g a) (first_layer w) _ _ q (Nat.le_refl _) G
  · exact fun i x hi hx => (hG.2 x).2 (layer_atom w hi hx)
  · intro i hi
    obtain ⟨u,v,hu,hv,hh⟩ := splitSum ht (show i ≤ k by omega)
    have hlen : q+1-(i+1) = k-i+1 := by omega
    refine ⟨a+(d+u),a+(b+u),?_,?_,by omega⟩
    · exact ⟨d+u,b+v,.cons hd hu,hlen.symm ▸ SumB.cons hb hv,rfl,by omega⟩
    · exact ⟨b+u,d+v,.cons hb hu,hlen.symm ▸ SumB.cons hd hv,rfl,by omega⟩
  · exact fun i j x hi hj hx hy => separate w (by omega) hx hy hj

/-- If a sum does not consist solely of d's, one can expose
a different term by commutativity. -/
private theorem expose (hs : SumB S n s) (hne : s ≠ n*d) :
    ∃ k b t, n = k+1 ∧ B S b ∧ d ≠ b ∧ SumB S k t ∧ s = b+t := by
  induction hs with
  | nil => simp at hne
  | @cons n u c hc hu ih =>
    by_cases h : d = c
    · subst c
      rw [Nat.succ_mul] at hne
      obtain ⟨k,b,t,hk,hb,hn,ht,he⟩ := ih (by omega)
      exact ⟨k+1,b,d+t,by omega,hb,hn,.cons hc ht,by omega⟩
    · exact ⟨n,c,u,rfl,hc,h,hu,rfl⟩

theorem uniform_steps (w : Witness S q g a) (hG : Atoms S G)
    (small : G.length ≤ 2*q) (hd : B S d) (hs : SumB S q s)
    (he : g = a + (d+s)) : s = q*d := by
  by_cases h : s = q*d
  · exact h
  obtain ⟨k,b,t,hk,hb,hne,ht,rfl⟩ := expose hs h
  have := mixed_bound w hG hk hd hb hne ht he
  omega

def InAP (a d n x : Nat) := ∃ i, i < n ∧ x = a+i*d

structure Progression (S : Semigroup) (q g a d : Nat) : Prop where
  witness : Witness S q g a
  step : B S d
  pos : 0 < d
  last : g = a+(q+1)*d
  missing : ¬ S.H (a+(q+1)*d)
  atoms : ∀ i, i ≤ q → Atom S (a+i*d)
  excluded : ∀ j, 2 ≤ j → j ≤ q+1 → ¬ B S (j*d)

theorem force_progression (w : Witness S q g a) (hG : Atoms S G)
    (small : G.length ≤ 2*q) : ∃ d, Progression S q g a d := by
  obtain ⟨t,ht,he⟩ := w.finish
  cases ht with
  | @cons _ s d hd hs =>
    have pos := step_positive w hs he
    have hu := uniform_steps w hG small hd hs he
    have last : g = a+(q+1)*d := by rw [Nat.succ_mul]; omega
    refine ⟨d,w,hd,pos,last,by rw [← last]; exact w.first.1.1,?_,?_⟩
    · intro i hi
      apply layer_atom w hi
      refine ⟨i*d,(q+1-i)*d,repeatStep hd i,repeatStep hd _,rfl,?_⟩
      rw [Nat.add_assoc,← Nat.add_mul,show i+(q+1-i)=q+1 by omega]
      exact last
    · intro j hj hj' hbad
      have short := SumB.cons hbad (repeatStep hd (q+1-j))
      apply w.first.1.1
      have hh := w.start.2 _ (pad short (by omega))
      rw [← Nat.add_mul,show j+(q+1-j)=q+1 by omega,← last] at hh
      exact hh

/-- Lemma 2.1, with the least escape and the starting exponent constructed
from the exact trace index. -/
theorem least_missing (idx : Index S q) (hq : 1 ≤ q)
    (hG : Atoms S G) (small : G.length ≤ 2*q) :
    ∃ g a d, Progression S q g a d := by
  obtain ⟨g,a,w⟩ := witness_exists idx hq
  obtain ⟨d,p⟩ := force_progression w hG small
  exact ⟨g,a,d,p⟩

private theorem removeAP (hd : 0 < d) (n : Nat)
    (nd : G.Nodup) (incl : ∀ x, InAP a d n x → x ∈ G) :
    ∃ R : List Nat, G.length = n + R.length ∧
      ∀ x, x ∈ R ↔ x ∈ G ∧ ¬ InAP a d n x := by
  induction n generalizing G with
  | zero =>
    exact ⟨G,by omega,by simp [InAP]⟩
  | succ n ih =>
    let y := a+n*d
    have hy := incl y ⟨n,by omega,rfl⟩
    have before : ∀ x, InAP a d n x → x ∈ G.erase y := by
      rintro x ⟨i,hi,rfl⟩
      have hlt := Nat.mul_lt_mul_of_pos_right hi hd
      have hne : a+i*d ≠ y := by unfold y; omega
      exact (List.mem_erase_of_ne hne).2 (incl _ ⟨i,by omega,rfl⟩)
    obtain ⟨R,hlen,hr⟩ := ih (nd.erase y) before
    rw [List.length_erase_of_mem hy] at hlen
    have hpos : G.length > 0 := by
      cases G with
      | nil => simp at hy
      | cons => simp
    refine ⟨R,by omega,?_⟩
    intro x
    rw [hr]
    constructor
    · rintro ⟨hm,hn⟩
      refine ⟨List.mem_of_mem_erase hm,?_⟩
      rintro ⟨i,hi,hx⟩
      by_cases he : i = n
      · subst i
        have hxy : x = y := hx
        rw [hxy] at hm
        exact nd.not_mem_erase hm
      exact hn ⟨i,by omega,hx⟩
    · rintro ⟨hm,hn⟩
      have hne : x ≠ y := fun h => hn ⟨n,by omega,h⟩
      refine ⟨(List.mem_erase_of_ne hne).2 hm,?_⟩
      rintro ⟨i,hi,he⟩
      exact hn ⟨i,by omega,he⟩

/-- The entrance to §2.2. Exactly one atom lies off the progression. -/
theorem one_exception (idx : Index S q) (hq : 2 ≤ q)
    (hG : Atoms S G) (hv : G.length = q+2) :
    ∃ g a d b, Progression S q g a d ∧ ¬ InAP a d (q+1) b ∧
      ∀ x, Atom S x ↔ InAP a d (q+1) x ∨ x = b := by
  obtain ⟨g,a,d,p⟩ := least_missing idx (by omega) hG (by omega)
  have incl : ∀ x, InAP a d (q+1) x → x ∈ G := by
    rintro x ⟨i,hi,rfl⟩
    exact (hG.2 _).2 (p.atoms i (by omega))
  obtain ⟨R,hlen,hr⟩ := removeAP p.pos (q+1) hG.1 incl
  have h1 : R.length = 1 := by omega
  have hs : ∃ b, R = [b] := by
    cases R with
    | nil => simp at h1
    | cons b t =>
      cases t with
      | nil => exact ⟨b,rfl⟩
      | cons => simp at h1
  obtain ⟨b,rfl⟩ := hs
  have hb := (hr b).1 (by simp)
  refine ⟨g,a,d,b,p,hb.2,?_⟩
  intro x
  rw [← hG.2]
  constructor
  · intro hm
    by_cases hi : InAP a d (q+1) x
    · exact Or.inl hi
    exact Or.inr (by simpa using (hr x).2 ⟨hm,hi⟩)
  · rintro (hi | rfl)
    · exact incl x hi
    · exact hb.1

/-- Covering the atoms suffices for covering all positive exponents. -/
theorem covers_of_atoms (h : ∀ x, Atom S x → T S q x) : Covers S q := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases hsplit : ∃ u v, M S u ∧ M S v ∧ x = u+v
    · obtain ⟨u,v,hu,hv,he⟩ := hsplit
      have hp := hv.2
      obtain ⟨a,t,ha,ht,hut⟩ := ih u (by omega) hu
      refine ⟨a+v,t,⟨S.add ha.1 hv.1,?_⟩,ht,by omega⟩
      intro s hs
      rw [show a+v+s = a+s+v by omega]
      exact S.add (ha.2 _ hs) hv.1
    exact h x ⟨hx,fun u v hu hv he => hsplit ⟨u,v,hu,hv,he⟩⟩

/-- The atoms generate the whole monoid by iterated addition. -/
theorem induction_atoms {P : Nat → Prop} (h0 : P 0)
    (step : ∀ x, Atom S x → P x)
    (add : ∀ u v, P u → P v → P (u+v)) (hx : S.H x) : P x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · exact hz.symm ▸ h0
    by_cases hsplit : ∃ u v, M S u ∧ M S v ∧ x = u+v
    · obtain ⟨u,v,hu,hv,he⟩ := hsplit
      have hp := hv.2
      have hp' := hu.2
      rw [he]
      exact add u v (ih u (by omega) hu.1) (ih v (by omega) hv.1)
    exact step x ⟨⟨hx,by omega⟩,fun u v hu hv he => hsplit ⟨u,v,hu,hv,he⟩⟩

namespace Example23

/- The interval description is verified below by closure and the
exact atom calculation, not by assuming the Python certificate. -/
def member (x : Nat) :=
  x = 0 ∨ (10 ≤ x ∧ x ≤ 12) ∨ (20 ≤ x ∧ x ≤ 25) ∨
  (30 ≤ x ∧ x ≤ 37) ∨ 40 ≤ x

def E : Semigroup where
  H := member
  zero := Or.inl rfl
  add := by intro x y hx hy; unfold member at *; omega
  F := 39
  gap := by unfold member; omega
  conductor := by intro x hx; unfold member; omega

theorem atoms : Atoms E [10,11,12,25] := by
  refine ⟨by decide,?_⟩
  intro x
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · change member x ∧ 0 < x
      unfold member
      omega
    intro u v hu hv
    change member u ∧ 0 < u at hu
    change member v ∧ 0 < v at hv
    unfold member at hu hv
    omega
  · rintro ⟨hx,ha⟩
    change member x ∧ 0 < x at hx
    unfold member at hx
    have cut : ∀ t, M E t → x > t → ¬ member (x-t) := by
      intro t ht hgt hm
      exact ha t (x-t) ht ⟨hm,by omega⟩ (by omega)
    have c10 := cut 10 (by change member 10 ∧ 0 < 10; unfold member; omega)
    have c11 := cut 11 (by change member 11 ∧ 0 < 11; unfold member; omega)
    have c12 := cut 12 (by change member 12 ∧ 0 < 12; unfold member; omega)
    unfold member at c10 c11 c12
    omega

theorem pf : PF E x ↔ x = 38 ∨ x = 39 := by
  constructor
  · rintro ⟨hg,h⟩
    change ¬ member x at hg
    have t10 : member (x+10) := h 10 (by change member 10 ∧ 0 < 10; unfold member; omega)
    have t11 : member (x+11) := h 11 (by change member 11 ∧ 0 < 11; unfold member; omega)
    have t12 : member (x+12) := h 12 (by change member 12 ∧ 0 < 12; unfold member; omega)
    have t25 : member (x+25) := h 25 (by change member 25 ∧ 0 < 25; unfold member; omega)
    unfold member at hg t10 t11 t12 t25
    omega
  · intro h
    constructor
    · change ¬ member x
      unfold member
      omega
    intro y hy
    change member y ∧ 0 < y at hy
    change member (x+y)
    unfold member at *
    omega

theorem steps : B E x ↔ x = 0 ∨ x = 1 := by
  constructor
  · rintro ⟨f,hf,he⟩
    change f+x = 39 at he
    have := pf.mp hf
    omega
  · rintro (rfl|rfl)
    · exact zero_B E
    · exact ⟨38,pf.mpr (Or.inl rfl),rfl⟩

theorem sums : SumB E n s ↔ s ≤ n := by
  constructor
  · intro hs
    induction hs with
    | nil => exact Nat.le_refl _
    | cons hb _ ih => have := steps.mp hb; omega
  · intro hs
    have h := repeatStep (steps.mpr (Or.inr rfl)) s
    rw [Nat.mul_one] at h
    exact pad h hs

theorem starts : I E n a ↔ ∀ t, t ≤ n → member (a+t) := by
  constructor
  · exact fun h t ht => h.2 t (sums.mpr ht)
  · intro h
    exact ⟨h 0 (Nat.zero_le _),fun t ht => h t (sums.mp ht)⟩

theorem index : Index E 2 := by
  constructor
  · apply covers_of_atoms
    intro x hx
    have h := (atoms.2 _).2 hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    by_cases he : x = 25
    · refine ⟨23,2,starts.mpr ?_,sums.mpr (by omega),by omega⟩
      intro t ht
      unfold member
      omega
    refine ⟨10,x-10,starts.mpr ?_,sums.mpr (by omega),by omega⟩
    intro t ht
    unfold member
    omega
  · intro hc
    obtain ⟨a,t,ha,ht,he⟩ := hc 10 (by change member 10 ∧ 0 < 10; unfold member; omega)
    have ht' := sums.mp ht
    have h0 := starts.mp ha 0 (by omega)
    have h3 := starts.mp ha 3 (by omega)
    unfold member at h0 h3
    omega

/-- The atom 25 has a unique start 23 = 11+12, which is not an atom. -/
theorem composite_start :
    (∀ x, (I E 2 x ∧ ∃ t, SumB E 2 t ∧ 25 = x+t) ↔ x = 23) ∧
    ¬ Atom E 23 ∧ M E 11 ∧ M E 12 ∧ 23 = 11+12 := by
  refine ⟨?_,?_,?_,?_,rfl⟩
  · intro x
    constructor
    · rintro ⟨h,t,ht,he⟩
      have := sums.mp ht
      have h2 := starts.mp h 2 (by omega)
      unfold member at h2
      omega
    · rintro rfl
      refine ⟨starts.mpr ?_,2,sums.mpr (by omega),rfl⟩
      intro t ht
      unfold member
      omega
  · rw [← atoms.2]
    decide
  · exact ((atoms.2 11).1 (by decide)).1
  · exact ((atoms.2 12).1 (by decide)).1

theorem instantiated :
    ∃ g a d b, Progression E 2 g a d ∧ ¬ InAP a d 3 b ∧
      ∀ x, Atom E x ↔ InAP a d 3 x ∨ x = b :=
  one_exception index (by decide) atoms rfl

end Example23
end TraceIndex

namespace TraceIndex

variable {S : Semigroup} {q g a d b t : Nat} {G : List Nat}

/-- Compare against the literal integer-valued PF definition on p. 1. -/
def InH (S : Semigroup) (z : Int) := ∃ n : Nat, S.H n ∧ z = n

def IntegerPF (S : Semigroup) (z : Int) :=
  ¬ InH S z ∧ ∀ x, M S x → InH S (z+x)

theorem pf_integer {z : Int} :
    IntegerPF S z ↔ ∃ f : Nat, PF S f ∧ z = f := by
  constructor
  · rintro ⟨hz,h⟩
    have hpos : 0 ≤ z := by
      by_cases hn : z < 0
      · let x := ((S.F : Int)-z).toNat
        have hx : S.F < x := by unfold x; omega
        obtain ⟨n,hn',he⟩ := h x ⟨S.conductor x hx,by omega⟩
        have hf : n = S.F := by unfold x at he; omega
        exact False.elim (S.gap (hf ▸ hn'))
      omega
    refine ⟨z.toNat,⟨fun hm => hz ⟨_,hm,by omega⟩,?_⟩,by omega⟩
    intro x hx
    obtain ⟨n,hn,he⟩ := h x hx
    rw [show z.toNat+x = n by omega]
    exact hn
  · rintro ⟨f,hf,rfl⟩
    constructor
    · rintro ⟨n,hn,he⟩
      exact hf.1 (by rw [show f=n by omega]; exact hn)
    · exact fun x hx => ⟨f+x,hf.2 x hx,by omega⟩

theorem canonical_integer :
    B S d ↔ ∃ z : Int, IntegerPF S z ∧ (d : Int) = (S.F : Int)-z := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨f,pf_integer.mpr ⟨f,hf,rfl⟩,by omega⟩
  · rintro ⟨z,hz,he⟩
    obtain ⟨f,hf,h⟩ := pf_integer.mp hz
    exact ⟨f,hf,by omega⟩

/-- The displayed atom list is just a finite presentation of the intrinsic set. -/
theorem atoms_exist (S : Semigroup) : ∃ G, Atoms S G := by
  letI : DecidablePred (Atom S) := fun _ => Classical.propDecidable _
  let G := (List.range (2*S.F+2)).filter (fun x => decide (Atom S x))
  have nd : (List.range (2*S.F+2)).Nodup := by apply List.nodup_range
  refine ⟨G,nd.filter _,?_⟩
  intro x
  simp only [G,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
  by_cases hlt : x < 2*S.F+2
  · exact hlt
  exact False.elim (hx.2 (S.F+1) (x-(S.F+1))
    ⟨S.conductor _ (by omega),by omega⟩ ⟨S.conductor _ (by omega),by omega⟩ (by omega))

/-- Every exposed step in every representation at this start is the
same d. Any chosen term can be put first by the commutative sum law. -/
theorem unique_step (p : Progression S q g a d) (hG : Atoms S G)
    (small : G.length ≤ 2*q) (hb : B S b) (ht : SumB S q t)
    (he : g = a + (b+t)) : b = d := by
  have ht' := uniform_steps p.witness hG small hb ht he
  have hl := p.last
  apply Nat.eq_of_mul_eq_mul_left (show 0 < q+1 by omega)
  rw [Nat.succ_mul]
  omega

theorem finite_bound (idx : Index S q) (hq : 1 ≤ q) (hG : Atoms S G) :
    q+1 ≤ G.length := by
  by_cases hs : G.length ≤ 2*q
  · obtain ⟨g,a,d,p⟩ := least_missing idx hq hG hs
    have incl : ∀ x, InAP a d (q+1) x → x ∈ G := by
      rintro x ⟨i,hi,rfl⟩
      exact (hG.2 _).2 (p.atoms i (by omega))
    obtain ⟨R,hlen,_⟩ := removeAP p.pos (q+1) hG.1 incl
    omega
  omega

end TraceIndex

namespace TraceIndex

variable {S : Semigroup} {q g a d b x : Nat}

/-- Every element either uses a non-a atom or is a multiple of a. -/
private theorem factor_or_multiple (hx : S.H x) (a : Nat) :
    a ∣ x ∨ ∃ c t, Atom S c ∧ c ≠ a ∧ S.H t ∧ x = c+t := by
  suffices ∀ y, S.H y → S.H y ∧ (a ∣ y ∨
      ∃ c t, Atom S c ∧ c ≠ a ∧ S.H t ∧ y = c+t) from (this x hx).2
  intro y hy
  refine induction_atoms (P := fun z => S.H z ∧ (a ∣ z ∨
      ∃ c t, Atom S c ∧ c ≠ a ∧ S.H t ∧ z = c+t)) ?_ ?_ ?_ hy
  · exact ⟨S.zero,.inl (Nat.dvd_zero a)⟩
  · intro z hz
    refine ⟨hz.1.1,?_⟩
    by_cases h : z = a
    · exact .inl (by rw [h]; exact Nat.dvd_refl _)
    exact .inr ⟨z,0,hz,h,S.zero,rfl⟩
  · rintro u v ⟨hu,fu⟩ ⟨hv,fv⟩
    refine ⟨S.add hu hv,?_⟩
    rcases fu with fu | ⟨c,t,hc,hne,ht,he⟩
    · rcases fv with fv | ⟨c,t,hc,hne,ht,he⟩
      · exact .inl (Nat.dvd_add fu fv)
      · exact .inr ⟨c,u+t,hc,hne,S.add hu ht,by omega⟩
    · exact .inr ⟨c,t+v,hc,hne,S.add ht hv,by omega⟩

theorem coprime_of_atoms
    (atoms : ∀ x, Atom S x ↔ InAP a d (q+1) x ∨ x = b)
    (hb : Nat.gcd a d ∣ b) : Nat.gcd a d = 1 := by
  have all : ∀ x, S.H x → Nat.gcd a d ∣ x := by
    intro x hx
    refine induction_atoms (P := fun z => Nat.gcd a d ∣ z)
      (Nat.dvd_zero _) ?_ (fun _ _ => Nat.dvd_add) hx
    intro y hy
    rcases (atoms y).1 hy with ⟨i,_,rfl⟩ | rfl
    · exact Nat.dvd_add (Nat.gcd_dvd_left _ _)
        (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ _))
    · exact hb
  apply Nat.eq_one_of_dvd_one
  apply (Nat.dvd_add_iff_right (all (S.F+1) (S.conductor _ (by omega)))).mpr
  exact all _ (S.conductor _ (by omega))

/-- Lemma 2.2(i), conditional on membership of b+d. -/
theorem negative_branch (p : Progression S q g a d)
    (outside : ¬ InAP a d (q+1) b)
    (atoms : ∀ x, Atom S x ↔ InAP a d (q+1) x ∨ x = b)
    (h : S.H (b+d)) :
    (∃ n, 1 ≤ n ∧ b+d = n*a) ∧ Nat.gcd a d = 1 := by
  have ab := (atoms b).2 (.inr rfl)
  have div : a ∣ b+d := by
    rcases factor_or_multiple h a with ha | ⟨c,t,hc,hne,ht,he⟩
    · exact ha
    exfalso
    rcases (atoms c).1 hc with ⟨i,hi,hci⟩ | hcb
    · cases i with
      | zero => simp at hci; exact hne hci
      | succ i =>
        rw [Nat.succ_mul] at hci
        by_cases hz : t = 0
        · exact outside ⟨i,by omega,by omega⟩
        exact ab.2 _ t (p.atoms i (by omega)).1 ⟨ht,by omega⟩ (by omega)
    · exact step_gap S p.step p.pos (by rw [show d=t by omega]; exact ht)
  constructor
  · obtain ⟨n,hn⟩ := div
    rw [Nat.mul_comm] at hn
    refine ⟨n,?_,hn⟩
    cases n with
    | zero => rw [Nat.zero_mul] at hn; have := p.pos; omega
    | succ => omega
  · apply coprime_of_atoms atoms
    exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_right a d)).mpr
      (Nat.dvd_trans (Nat.gcd_dvd_left a d) div)

end TraceIndex

namespace TraceIndex

variable {S : Semigroup} {q g a d b x : Nat}

/-- Below b, an exponent whose shift by d cannot be decomposed
must be a multiple of the last atom of the progression. -/
theorem endpoint_multiple
    (atoms : ∀ y, Atom S y ↔ InAP a d (q+1) y ∨ y = b)
    (hx : M S x) (lt : x < b)
    (stop : ∀ u v, M S u → M S v → x+d ≠ u+v) (off : ¬ InAP a d (q+1) (x+d)) :
    a+q*d ∣ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases split : ∃ u v, M S u ∧ M S v ∧ x = u+v
    · obtain ⟨u,v,hu,hv,he⟩ := split
      have pu := hu.2
      have pv := hv.2
      have left : ¬ S.H (u+d) := fun h =>
        stop (u+d) v ⟨h,by omega⟩ hv (by omega)
      have right : ¬ S.H (v+d) := fun h =>
        stop u (v+d) hu ⟨h,by omega⟩ (by omega)
      have sub : ∀ t, M S t → t < x → ¬ S.H (t+d) → a+q*d ∣ t := by
        intro t ht hlt gap
        apply ih t hlt ht (by omega)
        · rintro r s hr hs heq
          exact gap (by rw [heq]; exact S.add hr.1 hs.1)
        · exact fun hap => gap (((atoms _).2 (.inl hap)).1.1)
      rw [he]
      exact Nat.dvd_add (sub _ hu (by omega) left) (sub _ hv (by omega) right)
    have hat : Atom S x := ⟨hx,fun u v hu hv he => split ⟨u,v,hu,hv,he⟩⟩
    rcases (atoms x).1 hat with ⟨i,hi,he⟩ | he
    · by_cases h : i = q
      · rw [he,h]
        exact Nat.dvd_refl _
      exact False.elim (off ⟨i+1,by omega,by rw [Nat.succ_mul]; omega⟩)
    omega

/-- The part of Lemma 2.2(ii) with a predecessor b-d in H.
The hypothesis is expressed without truncated subtraction. -/
theorem positive_with_predecessor (p : Progression S q g a d)
    (outside : ¬ InAP a d (q+1) b)
    (atoms : ∀ y, Atom S y ↔ InAP a d (q+1) y ∨ y = b)
    (pred : ∃ y, S.H y ∧ b = y+d) :
    (∃ n, 2 ≤ n ∧ b = n*a+(n*q+1)*d) ∧ Nat.gcd a d = 1 := by
  obtain ⟨y,hy,he⟩ := pred
  have ab := (atoms b).2 (.inr rfl)
  have hp := p.pos
  have py : 0 < y := by
    by_cases hy0 : y = 0
    · exact False.elim (step_gap S p.step hp (by rw [show d=b by omega]; exact ab.1.1))
    omega
  have div := endpoint_multiple atoms (x := y) ⟨hy,py⟩ (by omega)
    (by rw [← he]; exact ab.2) (by rw [← he]; exact outside)
  obtain ⟨n,hn⟩ := div
  rw [Nat.mul_comm] at hn
  have h2 : 2 ≤ n := by
    by_cases h : n = 0
    · rw [h,Nat.zero_mul] at hn
      omega
    by_cases h1 : n = 1
    · rw [h1,Nat.one_mul] at hn
      have hg := p.last
      rw [Nat.succ_mul] at hg
      exact False.elim (p.witness.first.1.1 (by rw [show g=b by omega]; exact ab.1.1))
    omega
  constructor
  · refine ⟨n,h2,?_⟩
    rw [he,hn,Nat.mul_add,Nat.succ_mul,Nat.mul_assoc]
    omega
  · apply coprime_of_atoms atoms
    rw [he,hn]
    have hd := Nat.gcd_dvd_right a d
    have hlast := Nat.dvd_add (Nat.gcd_dvd_left a d)
      (Nat.dvd_trans hd (Nat.dvd_mul_left d q))
    exact Nat.dvd_add (Nat.dvd_trans hlast (Nat.dvd_mul_left _ n)) hd

end TraceIndex
