import Std

-- Counting.lean

/-! Finite cardinalities via duplicate-free lists.  No axioms about counting. -/
macro "by_contra " h:ident : tactic => `(tactic| (apply Classical.byContradiction; intro $h:ident))

namespace BC
open Classical
variable {α β : Type} {P Q : α → Prop} {R : β → Prop} {m n : Nat}

def Count (P : α → Prop) (n : Nat) : Prop :=
  ∃ L : List α, L.Nodup ∧ L.length = n ∧ ∀ x, x ∈ L ↔ P x

theorem leastNat {P : Nat → Prop} (h : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  obtain ⟨x, hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ y, y < x ∧ P y
    · obtain ⟨y, hy, py⟩ := e
      exact ih y hy py
    · exact ⟨x, hx, fun y py => Nat.le_of_not_gt (fun h => e ⟨y, h, py⟩)⟩

theorem greatestNat {P : Nat → Prop} (h : ∃ x, P x) (b : Nat) (hb : ∀ x, P x → x ≤ b) :
    ∃ x, P x ∧ ∀ y, P y → y ≤ x := by
  have : ∃ z, ∃ x, P x ∧ b - x = z := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨z,⟨x,hx,hz⟩,hz'⟩ := leastNat this
  refine ⟨x,hx,fun y hy => ?_⟩
  have := hz' _ ⟨y,hy,rfl⟩
  have := hb y hy
  omega

theorem listLen {L K : List α} (h : L.Nodup) (sub : ∀ x, x ∈ L → x ∈ K) :
    L.length ≤ K.length := by
  induction L generalizing K with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.nodup_cons.mp h
    have hak := sub a (by simp)
    have hn := ih (K := K.erase a) hL (by
      intro x hx
      have ne : x ≠ a := by rintro rfl; exact ha hx
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [hx])))
    rw [List.length_erase_of_mem hak] at hn
    have : 0 < K.length := List.length_pos_of_mem hak
    simp only [List.length_cons]
    omega

theorem listMap {L : List α} (h : L.Nodup) (f : α → β)
    (hi : ∀ x, x ∈ L → ∀ y, y ∈ L → f x = f y → x = y) : (L.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun {x y} hx hy ne e => ne (hi x hx y hy e)) h)

namespace Count

theorem congr (h : Count P n) (eq : ∀ x, P x ↔ Q x) : Count Q n := by
  obtain ⟨L,d,l,e⟩ := h
  exact ⟨L,d,l,fun x => (e x).trans (eq x)⟩

theorem le (hp : Count P m) (hq : Count Q n) (s : ∀ x, P x → Q x) : m ≤ n := by
  obtain ⟨L,d,rfl,e⟩ := hp
  obtain ⟨K,_,rfl,k⟩ := hq
  exact listLen d (fun x hx => (k x).mpr (s x ((e x).mp hx)))

theorem unique (hp : Count P m) (hq : Count P n) : m = n :=
  Nat.le_antisymm (hp.le hq (fun _ a => a)) (hq.le hp (fun _ a => a))

theorem singleton (x : α) : Count (fun y => y = x) 1 := by
  exact ⟨[x], by simp, rfl, by simp⟩

theorem positive (h : Count P n) (x : α) (p : P x) : 0 < n :=
  (singleton x).le h (by rintro _ rfl; exact p)

theorem exists_of_pos (h : Count P n) (hn : 0 < n) : ∃ a, P a := by
  obtain ⟨L,_,rfl,e⟩ := h
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil L (by intro h; simp [h] at hn)
  exact ⟨a,(e a).mp ha⟩

theorem one (h : Count P 1) : ∃ x, P x ∧ ∀ y, P y → y = x := by
  obtain ⟨L,_,l,e⟩ := h
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp l
  exact ⟨x,(e x).mp (by simp),fun y py => by simpa using (e y).mpr py⟩

theorem empty (h : Count P 0) (x : α) : ¬P x := fun hx => Nat.lt_irrefl _ (h.positive x hx)

theorem union (hp : Count P m) (hq : Count Q n) (disj : ∀ x, P x → Q x → False) :
    Count (fun x => P x ∨ Q x) (m+n) := by
  obtain ⟨L,d,rfl,e⟩ := hp
  obtain ⟨K,d',rfl,k⟩ := hq
  refine ⟨L++K,List.pairwise_append.mpr ⟨d,d',?_⟩,List.length_append,?_⟩
  · intro x hx y hy equ
    subst y
    exact disj x ((e x).mp hx) ((k x).mp hy)
  · intro x
    simp [e,k]

theorem finite_sub (hp : Count P m) (sub : ∀ x, Q x → P x) : ∃ n, Count Q n := by
  obtain ⟨L,d,_,e⟩ := hp
  refine ⟨_, L.filter (fun a => decide (Q a)), List.Pairwise.filter _ d, rfl, ?_⟩
  intro x
  simp only [List.mem_filter,decide_eq_true_eq,e]
  exact ⟨And.right,fun h => ⟨sub x h,h⟩⟩

theorem diff (hp : Count P m) (hq : Count Q n) (sub : ∀ x, Q x → P x) :
    Count (fun x => P x ∧ ¬Q x) (m-n) := by
  obtain ⟨k,hk⟩ := hp.finite_sub (Q := fun x => P x ∧ ¬ Q x) (fun _ h => h.1)
  have ha := (hk.union hq (fun _ u v => u.2 v)).congr (Q:=P) (by
    intro x
    by_cases e : Q x
    · simp [e, sub x e]
    · simp [e])
  have he := ha.unique hp
  rw [← he, Nat.add_sub_cancel]
  exact hk

theorem split (h : Count P m) (Q : α → Prop) : ∃ n k, n+k=m ∧
    Count (fun x => P x ∧ Q x) n ∧ Count (fun x => P x ∧ ¬ Q x) k := by
  obtain ⟨n,hp⟩ := h.finite_sub (Q := fun x => P x ∧ Q x) (fun _ p => p.1)
  have hn := hp.le h (fun _ p => p.1)
  refine ⟨n,m-n,by omega,hp,(h.diff hp (fun _ p => p.1)).congr ?_⟩
  intro x
  exact ⟨fun ⟨p,z⟩ => ⟨p,fun q => z ⟨p,q⟩⟩,fun ⟨p,z⟩ => ⟨p,fun t => z t.2⟩⟩

theorem map (h : Count P n) (f : α → β)
    (inj : ∀ x, P x → ∀ y, P y → f x = f y → x = y) :
    Count (fun b => ∃ x, P x ∧ f x = b) n := by
  obtain ⟨L,d,rfl,e⟩ := h
  refine ⟨L.map f,listMap d f (fun x hx y hy => inj x ((e x).mp hx) y ((e y).mp hy)),
    List.length_map _,?_⟩
  intro b
  simp only [List.mem_map,e]

theorem inject (h : Count P n) (hr : Count R m) (f : α → β)
    (into : ∀ x, P x → R (f x))
    (inj : ∀ x, P x → ∀ y, P y → f x = f y → x = y) : n ≤ m := by
  apply (h.map f inj).le hr
  rintro _ ⟨x,hx,rfl⟩
  exact into x hx

theorem prod (h : Count P n) (hr : Count R m) :
    Count (fun w : α × β => P w.1 ∧ R w.2) (n*m) := by
  obtain ⟨L,d,rfl,e⟩ := h
  suffices ∀ L : List α, L.Nodup →
      Count (fun w : α × β => w.1 ∈ L ∧ R w.2) (L.length*m) by
    exact (this L d).congr (by simp [e])
  intro K dK
  induction K with
  | nil => exact ⟨[],List.nodup_nil,by simp,by simp⟩
  | cons a K ih =>
    obtain ⟨ha,hK⟩ := List.nodup_cons.mp dK
    have u := (hr.map (fun b => (a,b)) (by simp)).congr
      (Q:= fun w : α × β => w.1 = a ∧ R w.2) (by
        rintro ⟨x,y⟩
        simp [eq_comm, and_comm])
    have t := (ih hK).union u (by rintro ⟨x,y⟩ ⟨hx,_⟩ ⟨e',_⟩; simp_all)
    rw [List.length_cons,Nat.succ_mul]
    exact t.congr (by rintro ⟨x,y⟩; simp [or_comm, or_and_right])

theorem fin (n : Nat) : Count (fun _ : Fin n => True) n := by
  refine ⟨List.finRange n,?_,List.length_finRange,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    have : i=j := congrArg Fin.val (by simpa [List.getElem_finRange] using eq :
        (⟨i,by simpa using hi⟩ : Fin n) = ⟨j,by simpa using hj⟩)
    omega
  · intro x
    refine ⟨fun _ => trivial, fun _ => List.mem_iff_getElem.mpr ⟨x.val,by simp,?_⟩⟩
    rw [List.getElem_finRange]
    rfl

theorem except (i : Fin n) : Count (fun j => j ≠ i) (n-1) :=
  ((fin n).diff (singleton i) (fun _ _ => trivial)).congr (by simp)

theorem range (n : Nat) : Count (fun k => k < n) n :=
  ⟨List.range n,List.nodup_range,List.length_range,fun _ => List.mem_range⟩

end Count
end BC

-- Utilities.lean

namespace BC
open Classical
variable {α β : Type} {P : α → Prop} {Q : β → Prop} {n m : Nat}

theorem selectOn [Nonempty β] {R : α → β → Prop}
    (h : ∀ a, P a → ∃ b, R a b) : ∃ f : α → β, ∀ a, P a → R a (f a) := by
  apply (Classical.skolem (b:=fun _ : α => β) (p:=fun a b => P a → R a b)).mp
  intro a
  by_cases h' : P a
  · obtain ⟨b,hb⟩ := h a h'
    exact ⟨b,fun _ => hb⟩
  · exact ⟨Classical.choice inferInstance,fun pa => False.elim (h' pa)⟩

theorem Count.label (h : Count P n) : ∃ g : Fin n → α,
    (∀ i, P (g i)) ∧ ∀ a, P a → ∃ i, g i = a := by
  obtain ⟨L,_,rfl,e⟩ := h
  exact ⟨L.get,fun i => (e _).mp (L.get_mem i), fun a ha => List.mem_iff_get.mp ((e a).mpr ha)⟩

theorem Count.pull (h : Count P n) (f : β → α) (g : α → β)
    (left : ∀ b, g (f b)=b) : ∃ k, Count (fun b => P (f b)) k := by
  obtain ⟨k,h'⟩ := h.finite_sub (Q:=fun a => P a ∧ f (g a)=a) (fun _ h => h.1)
  have d := h'.map g (by
    rintro a ⟨_,ea⟩ c ⟨_,ec⟩ e
    rw [←ea,←ec,e])
  refine ⟨k,d.congr ?_⟩
  intro b
  constructor
  · rintro ⟨a,⟨ha,e⟩,rfl⟩
    rwa [e]
  · exact fun hb => ⟨f b,⟨hb,by rw [left]⟩,left b⟩

theorem Count.saturate (h : Count P n) {R : α → Prop} (k : Count R n)
    (sub : ∀ x, P x → R x) (x : α) (hx : R x) : P x := by
  by_contra e
  have hd := k.diff h sub
  rw [Nat.sub_self] at hd
  exact hd.empty x ⟨hx,e⟩

theorem Count.exclude (hp : Count P n) (x : α) (hx : P x) :
    Count (fun y => P y ∧ y ≠ x) (n-1) :=
  hp.diff (Count.singleton x) (by rintro _ rfl; exact hx)

theorem Count.addOne (hp : Count P n) (x : α) (hx : ¬P x) :
    Count (fun a => P a ∨ a=x) (n+1) :=
  hp.union (Count.singleton x) (by rintro _ h rfl; exact hx h)

theorem Count.upperBy [Nonempty β] (h : Count P n) (k : Count Q m)
    (rel : α → β → Prop) (total : ∀ a, P a → ∃ b, Q b ∧ rel a b)
    (inj : ∀ a, P a → ∀ b, P b → ∀ z, Q z → rel a z → rel b z → a=b) :
    n ≤ m := by
  obtain ⟨f,hf⟩ := selectOn total
  refine h.inject k f (fun a ha => (hf a ha).1) ?_
  intro a ha b hb e
  exact inj a ha b hb (f b) (hf b hb).1 (e ▸ (hf a ha).2) (hf b hb).2

end BC

-- Numerical.lean

/-! Numerical semigroups on a missing axis. -/
namespace BC

theorem residue_diff {x y m : Nat} (hm : 0 < m) (hxy : x ≤ y)
    (hr : x % m = y % m) : ∃ k, y = x + m*k := by
  have hx := Nat.mod_add_div x m
  have hy := Nat.mod_add_div y m
  have hq : x/m ≤ y/m := Nat.le_of_mul_le_mul_left (by omega) hm
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hq
  rw [hk,Nat.mul_add] at hy
  exact ⟨k,by omega⟩

structure NS where
  has : Nat → Prop
  zero : has 0
  add : ∀ {x y}, has x → has y → has (x+y)
  m : Nat
  m2 : 2 ≤ m
  hm : has m
  least : ∀ {x}, has x → 0 < x → m ≤ x
  F : Nat
  gap : ¬has F
  top : ∀ {x}, ¬has x → x ≤ F

namespace NS
variable (T : NS) {a b x y z p q r n : Nat}

def Atom (x : Nat) : Prop :=
  T.has x ∧ 0 < x ∧ ∀ u v, T.has u → T.has v → u+v=x → u=0 ∨ v=0

def PF (x : Nat) : Prop :=
  ¬T.has x ∧ ∀ y, T.has y → 0 < y → T.has (x+y)

theorem mpos : 0 < T.m := Nat.lt_of_lt_of_le (by decide : 0 < 2) T.m2
theorem small (hx : 0 < x) (hl : x < T.m) : ¬T.has x :=
  fun h => Nat.not_le_of_lt hl (T.least h hx)
theorem noOne : ¬T.has 1 := T.small (by decide) T.m2
theorem Fpos : 0 < T.F := T.top T.noOne
theorem big (hx : T.F < x) : T.has x := by
  by_contra h
  have := T.top h
  omega
theorem mult (h : T.has x) (k : Nat) : T.has (x*k) := by
  induction k with
  | zero => simpa using T.zero
  | succ k ih => rw [Nat.mul_succ]; exact T.add ih h
theorem res (h : T.has (x % T.m)) : T.has x := by
  simpa only [Nat.mod_add_div] using T.add h (T.mult T.hm (x/T.m))
theorem resPos (hx : ¬T.has x) : 0 < x % T.m := by
  apply Nat.pos_of_ne_zero
  intro e
  exact hx (T.res (by rw [e]; exact T.zero))

theorem atom_m : T.Atom T.m := by
  refine ⟨T.hm,T.mpos,?_⟩
  intro a b ha hb he
  by_cases h : a=0
  · exact .inl h
  · have := T.least ha (by omega)
    exact .inr (by omega)

theorem getAtom (hx : T.has x) (hp : 0 < x) :
    ∃ a b, T.Atom a ∧ T.has b ∧ a+b=x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : T.Atom x
    · exact ⟨x,0,e,T.zero,rfl⟩
    · have bad : ¬∀ u v, T.has u → T.has v → u+v=x → u=0 ∨ v=0 :=
        fun z => e ⟨hx,hp,z⟩
      obtain ⟨a,bad⟩ := Classical.not_forall.mp bad
      obtain ⟨b,bad⟩ := Classical.not_forall.mp bad
      obtain ⟨ha,bad⟩ := Classical.not_imp.mp bad
      obtain ⟨hb,bad⟩ := Classical.not_imp.mp bad
      obtain ⟨he,hne⟩ := Classical.not_imp.mp bad
      obtain ⟨c,d,hc,hd,he'⟩ := ih a (by omega) ha (by omega)
      exact ⟨c,d+b,hc,T.add hd hb,by omega⟩

theorem minGen (h : Count T.Atom n) : 2 ≤ n := by
  have pos := h.positive _ T.atom_m
  by_cases e : n=1
  · rw [e] at h
    obtain ⟨a,_,all⟩ := h.one
    have div : ∀ x, T.has x → T.m ∣ x := by
      intro x hx
      induction x using Nat.strongRecOn with
      | ind x ih =>
        by_cases z : x=0
        · simp [z]
        obtain ⟨u,v,hu,hv,he⟩ := T.getAtom hx (by omega)
        have em : u = T.m := (all u hu).trans (all _ T.atom_m).symm
        have hd := ih v (by have := T.mpos; omega) hv
        rw [← he,em]
        exact Nat.dvd_add (Nat.dvd_refl _) hd
    have hd := Nat.dvd_sub (div (T.F+2) (T.big (by omega))) (div (T.F+1) (T.big (by omega)))
    have : T.m ∣ 1 := by rwa [show T.F+2-(T.F+1)=1 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) this
    have := T.m2
    omega
  · omega

theorem atomDiv (ha : T.Atom a) (hb : T.Atom b) (le : a ≤ b)
    (hr : a % T.m = b % T.m) : a=b := by
  obtain ⟨k,hk⟩ := residue_diff T.mpos le hr
  have := hb.2.2 a _ ha.1 (T.mult T.hm k) hk.symm
  have := ha.2.1
  omega

theorem genBound (h : Count T.Atom n) : n ≤ T.m := by
  refine h.inject (Count.range T.m) (fun x => x % T.m)
    (fun x _ => Nat.mod_lt _ T.mpos) ?_
  intro x hx y hy he
  rcases Nat.le_total x y with e|e
  · exact T.atomDiv hx hy e he
  · exact (T.atomDiv hy hx e he.symm).symm

theorem pfF : T.PF T.F :=
  ⟨T.gap,fun _ _ h => T.big (by omega)⟩

theorem dominates (hx : ¬T.has x) : ∃ u, T.has u ∧ T.PF (x+u) := by
  obtain ⟨u,⟨hu,hg⟩,hmax⟩ := greatestNat (P := fun v => T.has v ∧ ¬T.has (x+v))
    ⟨0,T.zero,hx⟩ T.F (by intro v hv; have := T.top hv.2; omega)
  refine ⟨u,hu,hg,?_⟩
  intro z hz hp
  rw [Nat.add_assoc]
  by_contra e
  have := hmax (u+z) ⟨T.add hu hz,e⟩
  omega

theorem pfEq (hp : T.PF p) (hq : T.PF q) (h : T.has z) (e : p+z=q) : p=q := by
  by_cases hz : z=0
  · omega
  · exact False.elim (hq.1 (e ▸ hp.2 z h (by omega)))

theorem pfcount : ∃ k, Count T.PF k := by
  exact (Count.range (T.F+1)).finite_sub (fun _ h => Nat.lt_succ_of_le (T.top h.1))

theorem twoGens (hn : Count T.Atom 2) :
    ∃ b, T.Atom b ∧ ∀ x, T.Atom x → x = T.m ∨ x = b := by
  have h := hn.diff (Count.singleton T.m) (by rintro _ rfl; exact T.atom_m)
  obtain ⟨b,hb,hb'⟩ := h.one
  refine ⟨b,hb.1,?_⟩
  intro x hx
  by_cases he : x=T.m
  · exact .inl he
  · exact .inr (hb' _ ⟨hx,he⟩)

theorem threeGens (hn : Count T.Atom 3) :
    ∃ a b, T.Atom a ∧ T.Atom b ∧ ∀ x, T.Atom x → x = T.m ∨ x = a ∨ x = b := by
  have h := hn.diff (Count.singleton T.m) (by rintro _ rfl; exact T.atom_m)
  obtain ⟨a,ha⟩ := h.exists_of_pos (by decide)
  have h' := h.diff (Count.singleton a) (by rintro _ rfl; exact ha)
  obtain ⟨b,hb,hb'⟩ := h'.one
  refine ⟨a,b,ha.1,hb.1.1,?_⟩
  intro x hx
  by_cases e : x=T.m
  · exact .inl e
  by_cases e' : x=a
  · exact .inr (.inl e')
  · exact .inr (.inr (hb' _ ⟨⟨hx,e⟩,e'⟩))

theorem aperyFactors
    (gen : ∀ x, T.Atom x → x = T.m ∨ x = a ∨ x = b)
    (hx : T.has x) (ap : ¬∃ y, T.has y ∧ x=y+T.m) :
    ∃ i j, x=a*i+b*j := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x=0
    · exact ⟨0,0,by simp [z]⟩
    obtain ⟨u,v,hu,hv,e⟩ := T.getAtom hx (by omega)
    have hu' := hu.2.1
    obtain ⟨i,j,ee⟩ := ih v (by omega) hv (by
      rintro ⟨w,hw,ew⟩
      exact ap ⟨u+w,T.add hu.1 hw,by omega⟩)
    rcases gen u hu with g|g|g
    · exact False.elim (ap ⟨v,hv,by omega⟩)
    · exact ⟨i+1,j,by rw [Nat.mul_succ]; omega⟩
    · exact ⟨i,j+1,by rw [Nat.mul_succ]; omega⟩

theorem pfFactors (gen : ∀ x, T.Atom x → x = T.m ∨ x = a ∨ x = b)
    (hp : T.PF p) : ∃ i j, p+T.m=a*i+b*j := by
  apply T.aperyFactors gen (hp.2 _ T.hm T.mpos)
  rintro ⟨y,hy,e⟩
  exact hp.1 ((show y=p by omega) ▸ hy)

theorem pf2 (hc : Count T.Atom 2) (hp : T.PF p) : p=T.F := by
  obtain ⟨a,ha,gen⟩ := T.twoGens hc
  have mults : ∀ q, T.PF q → ∃ i, q+T.m=a*i := by
    intro q hq
    obtain ⟨i,j,e⟩ := T.pfFactors (a:=a) (b:=a)
      (fun x hx => (gen x hx).imp_right Or.inl) hq
    exact ⟨i+j,by rw [Nat.mul_add]; exact e⟩
  obtain ⟨i,hi⟩ := mults p hp
  obtain ⟨j,hj⟩ := mults _ T.pfF
  have hf := T.top hp.1
  refine T.pfEq hp T.pfF (T.mult ha.1 (j-i)) ?_
  rw [Nat.mul_sub]
  omega

theorem reflect2 (hc : Count T.Atom 2) (hx : ¬T.has x) : T.has (T.F-x) := by
  obtain ⟨v,hv,p⟩ := T.dominates hx
  have := T.pf2 hc p
  rwa [show T.F-x=v by omega]

end NS
end BC

-- Staircase.lean

/-! A three-generated numerical semigroup has at most two pseudo-Frobenius
numbers. The selected Apéry exponents form a two-dimensional down-set. -/
namespace BC.NS
variable (T : NS) {x y u v a b p q r i j k l : Nat}

/-- No reduction by a positive multiple of the multiplicity, and break
ties by minimizing the first coefficient. -/
def Good (a b x y : Nat) : Prop :=
  ∀ i j k, a*x + b*y = a*i + b*j + T.m*k → k=0 ∧ x ≤ i

theorem goodDown (g : T.Good a b x y) (e : u ≤ x) (e' : v ≤ y) : T.Good a b u v := by
  intro i j k h
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le e
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le e'
  have := g (i+d) (j+f) k (by rw [hd,hf]; simp only [Nat.mul_add]; omega)
  omega

theorem goodPF (ha : T.has a) (hb : T.has b)
    (gen : ∀ x, T.Atom x → x = T.m ∨ x = a ∨ x = b)
    (hp : T.PF p) : ∃ i j, p+T.m=a*i+b*j ∧ T.Good a b i j := by
  obtain ⟨x,⟨y,hxy⟩,hle⟩ := leastNat (P:=fun i => ∃ j, p+T.m=a*i+b*j)
    (T.pfFactors gen hp)
  refine ⟨x,y,hxy,?_⟩
  intro i j k eq
  cases k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at eq
    exact ⟨rfl,hle i ⟨j,hxy.trans eq⟩⟩
  | succ k =>
    rw [Nat.mul_succ] at eq
    have h := T.add (T.add (T.mult ha i) (T.mult hb j)) (T.mult T.hm k)
    exact False.elim (hp.1 (by rwa [show p=a*i+b*j+T.m*k by omega]))

theorem nextBad (ha : T.Atom a) (gen : ∀ x, T.Atom x → x=T.m ∨ x=a ∨ x=b)
    (hp : T.PF p) (e : p+T.m=a*x+b*y) :
    ¬ T.Good a b (x+1) y := by
  intro g
  have h := hp.2 a ha.1 ha.2.1
  suffices ∃ i j k, p+a=a*i+b*j+T.m*k by
    obtain ⟨i,j,k,hk⟩ := this
    have := g i j (k+1) (by rw [Nat.mul_succ,Nat.mul_succ]; omega)
    omega
  generalize p + a = w at h ⊢
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases z : w=0
    · exact ⟨0,0,0,by simp [z]⟩
    obtain ⟨c,d,hc,hd,ee⟩ := T.getAtom h (by omega)
    have := hc.2.1
    obtain ⟨i,j,k,eq⟩ := ih d (by omega) hd
    rcases gen c hc with r|r|r
    · exact ⟨i,j,k+1,by rw [Nat.mul_succ];omega⟩
    · exact ⟨i+1,j,k,by rw [Nat.mul_succ];omega⟩
    · exact ⟨i,j+1,k,by rw [Nat.mul_succ];omega⟩

/-- A minimal exclusion with both coordinates positive has weight divisible by m. -/
theorem innerExclusion (gb : ¬ T.Good a b (x+1) (y+1))
    (gw : T.Good a b x (y+1)) (gs : T.Good a b (x+1) y) :
    ∃ k, a*(x+1)+b*(y+1)=T.m*k := by
  unfold Good at gb
  obtain ⟨i,gb⟩ := Classical.not_forall.mp gb
  obtain ⟨j,gb⟩ := Classical.not_forall.mp gb
  obtain ⟨k,gb⟩ := Classical.not_forall.mp gb
  obtain ⟨eq,fail⟩ := Classical.not_imp.mp gb
  cases i with
  | succ i =>
    rw [Nat.mul_succ a x,Nat.mul_succ a i] at eq
    have := gw i j k (by omega)
    omega
  | zero =>
    cases j with
    | zero => exact ⟨k,by simpa using eq⟩
    | succ j =>
      rw [Nat.mul_succ b y,Nat.mul_succ b j] at eq
      have := gs 0 j k (by omega)
      omega

/-- An interior minimal exclusion directly to the right of the corner. -/
def Cut (a b x : Nat) : Prop :=
  ∃ y k, a*(x+1)+b*(y+1)=T.m*k ∧
    T.Good a b x (y+1) ∧ T.Good a b (x+1) y

theorem cutRight (gb : ¬T.Good a b (x+1) y)
    (g : T.Good a b x y) (h : T.Good a b u v) (lt : x<u) : T.Cut a b x := by
  obtain ⟨w,hw,hmin⟩ := leastNat (P := fun w => ¬T.Good a b (x+1) w) ⟨y,gb⟩
  have le := hmin y gb
  cases w with
  | zero => exact False.elim (hw (T.goodDown h lt (Nat.zero_le _)))
  | succ w =>
    have gw := T.goodDown g (Nat.le_refl _) le
    have gs : T.Good a b (x+1) w := by
      by_contra e
      have := hmin w e
      omega
    obtain ⟨k,hk⟩ := T.innerExclusion hw gw gs
    exact ⟨w,k,hk,gw,gs⟩

theorem cutBad (c : T.Cut a b x) (d : T.Cut a b u) (lt : x<u) : False := by
  obtain ⟨y,k,eq,gw,gs⟩ := c
  obtain ⟨v,l,eq',gw',gs'⟩ := d
  have yv : v<y := by
    by_contra e
    have h := T.goodDown gw' lt (show y+1 ≤ v+1 by omega)
    have := h 0 0 k (by simpa using eq)
    omega
  have ga := T.goodDown gw' (u:=u-x) (v:=0) (by omega) (by omega)
  have gb := T.goodDown gs (u:=0) (v:=y-v) (by omega) (by omega)
  have rel : a*(u-x)+T.m*k = b*(y-v)+T.m*l := by
    have := Nat.mul_le_mul_left a (show x ≤ u by omega)
    have := Nat.mul_le_mul_left b (show v ≤ y by omega)
    rw [Nat.mul_succ,Nat.mul_succ] at eq eq'
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  rcases Nat.le_total k l with le|le
  · have := Nat.mul_le_mul_left T.m le
    have := ga 0 (y-v) (l-k) (by rw [Nat.mul_sub T.m]; simp; omega)
    omega
  · have := Nat.mul_le_mul_left T.m le
    have := gb (u-x) 0 (k-l) (by rw [Nat.mul_sub T.m]; simp; omega)
    have kl : k=l := by omega
    have := ga 0 (y-v) 0 (by simp; rw [kl] at rel; omega)
    omega

theorem cutUnique (c : T.Cut a b x) (d : T.Cut a b y) : x=y := by
  by_cases lt : x<y
  · exact False.elim (T.cutBad c d lt)
  by_cases gt : y<x
  · exact False.elim (T.cutBad d c gt)
  omega

theorem pfVertical (hb : T.has b) (hp : T.PF p) (hq : T.PF q)
    (e : p+T.m=a*x+b*y) (e' : q+T.m=a*x+b*v) : p=q := by
  rcases Nat.le_total y v with h|h
  · have := Nat.mul_le_mul_left b h
    exact T.pfEq hp hq (T.mult hb (v-y)) (by rw [Nat.mul_sub];omega)
  · have := Nat.mul_le_mul_left b h
    exact (T.pfEq hq hp (T.mult hb (y-v)) (by rw [Nat.mul_sub];omega)).symm

theorem typeThree (hc : Count T.Atom 3) (hp : T.PF p) (hq : T.PF q) (hr : T.PF r) :
    p=q ∨ p=r ∨ q=r := by
  obtain ⟨a,b,ha,hb,gen⟩ := T.threeGens hc
  obtain ⟨i,j,ep,gp⟩ := T.goodPF ha.1 hb.1 gen hp
  obtain ⟨k,l,eq,gq⟩ := T.goodPF ha.1 hb.1 gen hq
  obtain ⟨u,v,er,gr⟩ := T.goodPF ha.1 hb.1 gen hr
  by_cases e : i=k
  · subst k; exact .inl (T.pfVertical hb.1 hp hq ep eq)
  by_cases e' : i=u
  · subst u; exact .inr (.inl (T.pfVertical hb.1 hp hr ep er))
  by_cases e'' : k=u
  · subst u; exact .inr (.inr (T.pfVertical hb.1 hq hr eq er))
  have cp {w z : Nat} := T.cutRight (u:=w) (v:=z) (T.nextBad ha gen hp ep) gp
  have cq {w z : Nat} := T.cutRight (u:=w) (v:=z) (T.nextBad ha gen hq eq) gq
  have cr {w z : Nat} := T.cutRight (u:=w) (v:=z) (T.nextBad ha gen hr er) gr
  exfalso
  by_cases eh : i<k
  · have c := cp gq eh
    by_cases ek : k<u
    · exact e (T.cutUnique c (cq gr ek))
    · exact e' (T.cutUnique c (cr gq (by omega)))
  · have c := cq gp (by omega)
    by_cases ek : i<u
    · exact e (T.cutUnique (cp gr ek) c)
    · exact e'' (T.cutUnique c (cr gp (by omega)))

theorem almostTop {x : Nat} (hx : ¬T.has x) (lt : T.F < x+T.m) : T.PF x := by
  refine ⟨hx,?_⟩
  intro y hy hpos
  have := T.least hy hpos
  exact T.big (by omega)

theorem lastTwo (hc : Count T.Atom 3) : T.has (T.F-1) ∨ T.has (T.F-2) := by
  have hm := T.genBound hc
  have f2 : 2 ≤ T.F := T.top (T.small (by decide : 0 < 2) hm)
  by_cases h : T.has (T.F-1)
  · exact .inl h
  right
  by_contra e
  have := T.typeThree hc T.pfF (T.almostTop h (by omega)) (T.almostTop e (by omega))
  omega

theorem reflect3 (hc : Count T.Atom 3) (h : ¬T.has (T.F-1)) (hx : ¬T.has x) :
    T.has (T.F-x) ∨ (x < T.F ∧ T.has (T.F-1-x)) := by
  obtain ⟨u,hu,hp⟩ := T.dominates hx
  have := T.Fpos
  have := T.m2
  rcases T.typeThree hc T.pfF (T.almostTop h (by omega)) hp with e|e|e
  · omega
  · left; rwa [show T.F-x=u by omega]
  · exact .inr ⟨by omega,by rwa [show T.F-1-x=u by omega]⟩

end BC.NS

-- Four.lean

/-! Four-generator bound by pairing opposite positions. A generator is occupied
if some factorization uses it. A marked position is occupied or is the first
side of a comparison of pure rows. No two opposite positions are marked. -/
namespace BC.NS

def Almost (T : NS) : Prop :=
  ∀ p, T.PF p → p ≠ T.F → T.PF (T.F-p)

namespace Four
abbrev I := Fin 4
abbrev Row := Nat × I
abbrev Pos := Row × I

structure Data where
  T : NS
  g : I → Nat
  atom : ∀ i, T.Atom (g i)
  generates : ∀ a, T.Atom a → ∃ i, g i=a
  am : T.Almost

namespace Data
variable (A : Data) {p q s : Nat} {i j k : I}

def P (p : Nat) : Prop := A.T.PF p ∧ p ≠ A.T.F
def valid (r : Row) : Prop := A.P r.1
def off (z : Pos) : Prop := A.valid z.1 ∧ z.1.2 ≠ z.2

def occ (p : Nat) (i k : I) : Prop :=
  ∃ z, A.T.has z ∧ p + A.g i = A.g k + z

def comp (p : Nat) (i k : I) : Prop :=
  ∃ q j a b, A.P q ∧ p + A.g i = A.g j * a ∧ q + A.g k = A.g j * b ∧
    b ≤ a ∧ (a = b → i.val < k.val)

def mark (p : Nat) (i k : I) : Prop := A.occ p i k ∨ A.comp p i k
def selected (z : Pos) : Prop := A.off z ∧ A.mark z.1.1 z.1.2 z.2
def flip (z : Pos) : Pos := ((A.T.F-z.1.1,z.2),z.1.2)

theorem paired (hp : A.P p) : A.P (A.T.F-p) := by
  have : p ≠ 0 := fun e => hp.1.1 (e ▸ A.T.zero)
  have := A.T.top hp.1.1
  exact ⟨A.am _ hp.1 hp.2,by omega⟩

theorem oppositeOcc (eq : p+q=A.T.F)
    (h : A.occ p i k) (h' : A.occ q k i) : False := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,e'⟩ := h'
  exact A.T.gap (by rw [show A.T.F=u+v by omega]; exact A.T.add hu hv)

theorem oppositeMixed (eq : p+q=A.T.F) (c : A.comp p i k) (o : A.occ q k i) : False := by
  obtain ⟨r,j,a,b,hr,ep,er,le,_⟩ := c
  obtain ⟨u,hu,eu⟩ := o
  have hm := Nat.mul_le_mul_left (A.g j) le
  have h := A.T.add (A.T.mult (A.atom j).1 (a-b)) hu
  have ne := hr.2
  apply A.T.gap
  have he : A.T.F=r+(A.g j*(a-b)+u) := by rw [Nat.mul_sub]; omega
  exact he.symm ▸ hr.1.2 _ h (by omega)

theorem oppositeComp (eq : p+q=A.T.F) (c : A.comp p i k) (d : A.comp q k i) : False := by
  obtain ⟨r,j,a,b,hr,ep,er,le,ti⟩ := c
  obtain ⟨r',j',a',b',hr',eq',er',le',tk⟩ := d
  have h := A.T.add (A.T.mult (A.atom j).1 (a-b)) (A.T.mult (A.atom j').1 (a'-b'))
  have hm := Nat.mul_le_mul_left (A.g j) le
  have hm' := Nat.mul_le_mul_left (A.g j') le'
  have he : A.T.F=r+(r'+(A.g j*(a-b)+A.g j'*(a'-b'))) := by
    rw [Nat.mul_sub,Nat.mul_sub]; omega
  have pos : 0 < A.g j*(a-b)+A.g j'*(a'-b') := by
    by_cases lt : b<a
    · have := Nat.mul_pos (A.atom j).2.1 (show 0<a-b by omega)
      omega
    have := ti (by omega)
    have := Nat.mul_pos (A.atom j').2.1 (show 0<a'-b' by omega)
    omega
  have e := hr'.1.2 _ h pos
  exact A.T.gap (by rw [he]; exact hr.1.2 _ e (by omega))

theorem opposite (eq : p+q=A.T.F)
    (u : A.mark p i k) (v : A.mark q k i) : False := by
  rcases u with o|c <;> rcases v with o'|c'
  · exact A.oppositeOcc eq o o'
  · exact A.oppositeMixed (by omega : q+p=A.T.F) c' o
  · exact A.oppositeMixed eq c o'
  · exact A.oppositeComp eq c c'

theorem flipValid (z : Pos) (h : A.off z) : A.off (A.flip z) :=
  ⟨A.paired h.1,Ne.symm h.2⟩

theorem flipFlip (z : Pos) (h : A.off z) : A.flip (A.flip z) = z := by
  rcases z with ⟨⟨p,i⟩,k⟩
  have hp : p ≤ A.T.F := A.T.top h.1.1.1
  simp [flip,Nat.sub_sub_self hp]

theorem noBoth (z : Pos) (h : A.selected z) (h' : A.selected (A.flip z)) : False :=
  A.opposite (Nat.add_sub_of_le (A.T.top h.1.1.1.1)) h.2 h'.2

theorem occNe (hp : A.P p) (h : A.occ p i k) : i ≠ k := by
  rintro rfl
  obtain ⟨z,hz,e⟩ := h
  exact hp.1.1 ((show z=p by omega) ▸ hz)

theorem first (r : Row) (hr : A.valid r) : ∃ j, A.occ r.1 r.2 j := by
  have ag := A.atom r.2
  obtain ⟨a,b,ha,hb,e⟩ := A.T.getAtom (hr.1.2 _ ag.1 ag.2.1) (by have := ag.2.1; omega)
  obtain ⟨j,hj⟩ := A.generates a ha
  exact ⟨j,b,hb,by rw [hj,e]⟩

theorem singleTarget {w : Nat} (hw : A.T.has w)
    (only : ∀ k t, A.T.has t → w=A.g k+t → k=j) :
    ∃ a, w=A.g j*a := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases z : w=0
    · exact ⟨0,by simp [z]⟩
    obtain ⟨b,c,hb,hc,e⟩ := A.T.getAtom hw (by omega)
    obtain ⟨k,hk⟩ := A.generates _ hb
    have ek := only k c hc (by rw [hk,e])
    have := hb.2.1
    obtain ⟨d,hd⟩ := ih c (by omega) hc (by
      intro l t ht et
      exact only l (t+b) (A.T.add ht hb.1) (by omega))
    subst k
    exact ⟨d+1,by rw [Nat.mul_succ];omega⟩

theorem singleRow (hp : A.P p)
    (only : ∀ k, i≠k → A.mark p i k → k=j) :
    ∃ a, p + A.g i=A.g j*a := by
  apply A.singleTarget (hp.1.2 _ (A.atom i).1 (A.atom i).2.1)
  intro k t ht eq
  have h : A.occ p i k := ⟨t,ht,eq⟩
  exact only _ (A.occNe hp h) (.inl h)

theorem singleInj (hp : A.P p) (hq : A.P q)
    (hi : i ≠ j) (hk : k ≠ j)
    (oi : ∀ u, i ≠ u → A.mark p i u → u=j)
    (ok : ∀ u, k ≠ u → A.mark q k u → u=j) :
    (p,i)=(q,k) := by
  obtain ⟨a,ep⟩ := A.singleRow hp oi
  obtain ⟨b,eq⟩ := A.singleRow hq ok
  by_cases e : i=k
  · subst k
    have pe : p=q := by
      rcases Nat.le_total a b with h|h
      · have := Nat.mul_le_mul_left (A.g j) h
        exact A.T.pfEq hp.1 hq.1 (A.T.mult (A.atom j).1 (b-a)) (by rw [Nat.mul_sub];omega)
      · have := Nat.mul_le_mul_left (A.g j) h
        exact (A.T.pfEq hq.1 hp.1 (A.T.mult (A.atom j).1 (a-b)) (by rw [Nat.mul_sub];omega)).symm
    rw [pe]
  exfalso
  by_cases orient : b ≤ a ∧ (a=b → i.val < k.val)
  · exact hk (oi k e (.inr ⟨q,j,a,b,hq,ep,eq,orient⟩))
  · have ab : a ≤ b := Nat.le_of_not_gt (fun h => orient ⟨Nat.le_of_lt h,by omega⟩)
    have kb : b=a → k.val < i.val := by
      intro ba
      have ne : i.val ≠ k.val := fun h => e (Fin.ext h)
      by_contra no
      exact orient ⟨by omega,by omega⟩
    exact hi (ok i (Ne.symm e) (.inr ⟨p,j,b,a,hp,eq,ep,ab,kb⟩))



theorem offCount (h : Count A.valid s) : Count A.off (3*s) := by
  have allpos := (h.prod (Count.fin 4)).congr (Q:=fun z : Pos => A.valid z.1) (by simp)
  have diagonal := (h.map (fun r => (r,r.2)) (fun _ _ _ _ e => congrArg Prod.fst e)).congr
    (Q:=fun z : Pos => A.valid z.1 ∧ z.1.2=z.2) (by
      rintro ⟨r,k⟩
      constructor
      · rintro ⟨u,h,ee⟩
        have : u=r := congrArg Prod.fst ee
        subst u
        exact ⟨h,congrArg Prod.snd ee⟩
      · rintro ⟨h,e⟩
        exact ⟨r,h,Prod.ext rfl e⟩)
  have hd := allpos.diff diagonal (fun _ z => z.1)
  rw [show s*4-s=3*s by omega] at hd
  apply hd.congr
  intro z
  exact ⟨fun ⟨v,h⟩ => ⟨v,fun e => h ⟨v,e⟩⟩,fun ⟨v,e⟩ => ⟨v,fun u => e u.2⟩⟩

theorem upper {n : Nat} (hc : Count A.off s) (h : Count A.selected n) : n+n ≤ s := by
  have hin := h.map A.flip (by
    intro x hx y hy e
    exact (A.flipFlip _ hx.1).symm.trans ((congrArg A.flip e).trans (A.flipFlip _ hy.1)))
  have u := h.union hin (by
    rintro _ hx ⟨x,hx',rfl⟩
    exact A.noBoth x hx' hx)
  apply u.le hc
  rintro z (hz|⟨x,hx,rfl⟩)
  · exact hz.1
  · exact A.flipValid x hx.1

def extra (f : Row → I) (r : Row) : Prop := ∃ k, A.selected (r,k) ∧ f r ≠ k

theorem fewExceptions {n : Nat} (f : Row → I) (hf : ∀ r, A.valid r → A.occ r.1 r.2 (f r))
    (hs : Count (fun r => A.valid r ∧ ¬A.extra f r) n) : n ≤ 4 := by
  refine hs.inject (Count.fin 4) f (fun _ _ => trivial) ?_
  intro r hr t ht e
  have ze : r.2 ≠ f r := A.occNe hr.1 (hf r hr.1)
  have zt : t.2 ≠ f r := by rw [e]; exact A.occNe ht.1 (hf t ht.1)
  apply A.singleInj hr.1 ht.1 ze zt
  · intro k ne mk
    by_contra bad
    exact hr.2 ⟨k,⟨⟨hr.1,ne⟩,mk⟩,Ne.symm bad⟩
  · intro k ne mk
    rw [e]
    by_contra bad
    exact ht.2 ⟨k,⟨⟨ht.1,ne⟩,mk⟩,Ne.symm bad⟩

theorem lower {n : Nat} (hv : Count A.valid s) (hm : Count A.selected n) :
    2*s ≤ n+4 := by
  obtain ⟨f,hf⟩ := selectOn (P:=A.valid) (R:=fun r j => A.occ r.1 r.2 j) A.first
  obtain ⟨a,b,e,h2,h1⟩ := hv.split (A.extra f)
  have hb := A.fewExceptions f hf h1
  obtain ⟨g,hg⟩ := selectOn (P:=fun r => A.valid r ∧ A.extra f r)
    (R:=fun r k => A.selected (r,k) ∧ f r ≠ k) (fun _ h => h.2)
  have firsts := hv.map (fun r => (r,f r)) (fun _ _ _ _ e => congrArg Prod.fst e)
  have seconds := h2.map (fun r => (r,g r)) (fun _ _ _ _ e => congrArg Prod.fst e)
  have hu := firsts.union seconds (by
    rintro _ ⟨r,h,rfl⟩ ⟨t,h',ee⟩
    have et : t=r := congrArg Prod.fst ee
    subst t
    exact (hg r h').2 (congrArg Prod.snd ee.symm))
  have hle := hu.le hm (by
    rintro _ (⟨r,h,rfl⟩|⟨r,h,rfl⟩)
    · exact ⟨⟨h,A.occNe h (hf r h)⟩,.inl (hf r h)⟩
    · exact (hg _ h).1)
  omega

theorem bound (hc : Count A.P s) : s ≤ 2 := by
  have hr := (hc.prod (Count.fin 4)).congr (Q:=A.valid) (by simp [valid])
  have hoff := A.offCount hr
  obtain ⟨n,h⟩ := hoff.finite_sub (Q:=A.selected) (fun _ p => p.1)
  have hi := A.upper hoff h
  have lo := A.lower hr h
  omega
end Data
end Four

theorem fourBound (T : NS) (hc : Count T.Atom 4) (am : T.Almost)
    {n : Nat} (ht : Count T.PF n) : n ≤ 3 := by
  obtain ⟨g,ag,gen⟩ := hc.label
  let D : Four.Data := ⟨T,g,ag,gen,am⟩
  have h := D.bound (ht.exclude T.F T.pfF)
  omega

end BC.NS

-- Vectors.lean

/-! A Frobenius gap f automatically bounds the complement inside a finite
box. We write vectors as functions indexed by Fin d. -/
namespace BC

abbrev V (d : Nat) := Fin d → Nat
variable {d : Nat} {i j k : Fin d} {a b c n : Nat} {x y z : V d}
instance : Zero (V d) := ⟨fun _ => 0⟩
instance : Add (V d) := ⟨fun x y i => x i + y i⟩
instance : Sub (V d) := ⟨fun x y i => x i - y i⟩

@[simp] theorem vz (i : Fin d) : (0 : V d) i = 0 := rfl
@[simp] theorem va (x y : V d) (i : Fin d) : (x+y) i=x i+y i := rfl
@[simp] theorem vs (x y : V d) (i : Fin d) : (x-y) i=x i-y i := rfl
@[simp] theorem add0 (x : V d) : x+0=x := by funext k; simp
@[simp] theorem zeroAdd (x : V d) : 0+x=x := by funext k; simp
theorem vcomm (x y : V d) : x+y=y+x := by funext k; simp [Nat.add_comm]
theorem vassoc (x y z : V d) : (x+y)+z=x+(y+z) := by funext k; simp [Nat.add_assoc]
theorem vcancel (e : x+y=x+z) : y=z := by
  funext k
  exact Nat.add_left_cancel (congrFun e k : x k+y k=x k+z k)
theorem nonzero (h : 0 < x i) : x ≠ 0 := by
  intro e
  simp [e] at h
theorem somePos (h : x ≠ 0) : ∃ i, 0 < x i := by
  by_contra e
  apply h
  funext i
  exact Nat.eq_zero_of_not_pos (fun p => e ⟨i,p⟩)

def ray (i : Fin d) (a : Nat) : V d := fun j => if j=i then a else 0
def duo (i : Fin d) (a : Nat) (j : Fin d) (b : Nat) : V d := ray i a + ray j b

@[simp] theorem raySame (i : Fin d) (a : Nat) : ray i a i = a := by simp [ray]
@[simp] theorem rayOther (h : j≠i) (a : Nat) : ray i a j = 0 := by simp [ray,h]
@[simp] theorem rayZero (i : Fin d) : ray i 0 = 0 := by funext k; simp [ray]
theorem rayPos (i : Fin d) (h : 0 < a) : ray i a ≠ 0 := nonzero (i:=i) (by simpa)
theorem rayInj (h : ray i a=ray i b) : a=b := by simpa using congrFun h i
theorem rayIdx (h : ray i a=ray j b) (ha : 0<a) : i=j := by
  by_contra e
  have := congrFun h i
  simp [e] at this
  omega
theorem rayAdd (i : Fin d) (a b : Nat) : ray i (a+b)=ray i a+ray i b := by
  funext k
  by_cases e : k=i <;> simp [e]
@[simp] theorem duoL (h : i≠j) (a b : Nat) : duo i a j b i = a := by simp [duo,h]
@[simp] theorem duoR (h : j≠i) (a b : Nat) : duo i a j b j = b := by simp [duo,h]
@[simp] theorem duoO (e : k≠i) (e' : k≠j) (a b : Nat) :
    duo i a j b k = 0 := by simp [duo,e,e']
theorem duoSwap (i : Fin d) (a : Nat) (j : Fin d) (b : Nat) :
    duo i a j b=duo j b i a := vcomm _ _
theorem duoAdd (i : Fin d) (a x : Nat) (j : Fin d) (b y : Nat) :
    duo i (a+x) j (b+y)=duo i a j b+duo i x j y := by
  unfold duo
  rw [rayAdd,rayAdd]
  funext k
  simp only [va];omega
theorem duoIdx (hi : j≠i) (h : duo i a j b=duo i c k n) (hb : 0 < b) : j=k := by
  by_contra e
  have := congrFun h j
  simp [duo,hi,e] at this
  omega
theorem duoNotRay (hij : i≠j) (ha : 0<a) (hb : 0<b) :
    duo i a j b ≠ ray k n := by
  intro e
  have yi := congrFun e i
  have yj := congrFun e j
  by_cases h : i=k
  · subst k
    simp [duo,Ne.symm hij] at yj
    omega
  · simp [duo,hij,h] at yi
    omega

def onRay (x : V d) (i : Fin d) : Prop := ∀ k, k≠i → x k=0
def onPlane (x : V d) (i j : Fin d) : Prop := ∀ k, k≠i → k≠j → x k=0

theorem asRay (h : onRay x i) : x=ray i (x i) := by
  funext k
  by_cases e : k=i
  · simp [e]
  · simp [e,h k e]
theorem asDuo (hij : i≠j) (h : onPlane x i j) :
    x=duo i (x i) j (x j) := by
  funext k
  by_cases e : k=i
  · simp [e,hij]
  by_cases e' : k=j
  · simp [e',Ne.symm hij]
  · simp [e,e',h k e e']
theorem partsRay (e : x+y=ray i a) : onRay x i ∧ onRay y i := by
  constructor <;> intro k ne <;> have := congrFun e k <;> simp [ne] at this <;> omega
theorem partsPlane (e : x+y=duo i a j b) : onPlane x i j ∧ onPlane y i j := by
  constructor <;> intro k ni nj <;> have := congrFun e k <;> simp [ni,nj] at this <;> omega

def total (x : V d) : Nat := ((List.finRange d).map x).sum

theorem totalAdd (x y : V d) : total (x+y)=total x+total y := by
  unfold total
  induction List.finRange d with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons,va,ih]; omega

theorem totalPos (h : x≠0) : 0<total x := by
  obtain ⟨i,hi⟩ := somePos h
  have hmem : i ∈ List.finRange d :=
    List.mem_iff_getElem.mpr ⟨i.val,by simp,by rw [List.getElem_finRange];rfl⟩
  unfold total
  generalize List.finRange d = L at hmem ⊢
  induction L with
  | nil => contradiction
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hmem with e|e
    · subst a;omega
    · have := ih e;omega

structure FG (d : Nat) where
  has : V d → Prop
  zero : has 0
  add : ∀ {x y}, has x → has y → has (x+y)
  f : V d
  gap : ¬has f
  top : ∀ {x}, ¬has x → ∀ i, x i ≤ f i

namespace FG
variable (S : FG d)
def Atom (x : V d) : Prop :=
  S.has x ∧ x ≠ 0 ∧ ∀ y z, S.has y → S.has z → y+z=x → y=0 ∨ z=0
def PF (x : V d) : Prop :=
  ¬S.has x ∧ ∀ y, S.has y → y ≠ 0 → S.has (x+y)
def Almost : Prop := ∀ x, S.PF x → x ≠ S.f → S.PF (S.f-x)
def Missing (i : Fin d) : Prop := ¬S.has (ray i 1)
def Sym : Prop := ∀ x, S.PF x → x=S.f

theorem big (h : S.f i < x i) : S.has x := by
  by_contra e
  exact Nat.not_le_of_lt h (S.top e i)

theorem pfF : S.PF S.f := by
  refine ⟨S.gap,?_⟩
  intro y _ ne
  obtain ⟨i,hi⟩ := somePos ne
  exact S.big (i:=i) (by simp [hi])

theorem symCount (h : S.Sym) : Count S.PF 1 := by
  apply (Count.singleton S.f).congr
  intro x
  exact ⟨fun e => e.symm ▸ S.pfF,h x⟩

theorem reflect (p : S.PF x) (h : S.has (S.f-x)) : x=S.f := by
  have e : x+(S.f-x)=S.f := by
    funext i
    exact Nat.add_sub_of_le (S.top p.1 i)
  by_cases z : S.f-x=0
  · simpa [z] using e
  · exact False.elim (S.gap (e ▸ p.2 _ h z))

theorem posAtom (hx : S.has x) (pos : 0 < x i) :
    ∃ u v, S.Atom u ∧ 0 < u i ∧ S.has v ∧ u+v=x := by
  generalize e : total x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : S.Atom x
    · exact ⟨x,0,h,pos,S.zero,add0 _⟩
    have bad : ¬∀ y z, S.has y → S.has z → y+z=x → y=0 ∨ z=0 :=
      fun z => h ⟨hx,nonzero pos,z⟩
    obtain ⟨y,bad⟩ := Classical.not_forall.mp bad
    obtain ⟨z,bad⟩ := Classical.not_forall.mp bad
    obtain ⟨hy,bad⟩ := Classical.not_imp.mp bad
    obtain ⟨hz,bad⟩ := Classical.not_imp.mp bad
    obtain ⟨he,hne⟩ := Classical.not_imp.mp bad
    subst x
    rw [totalAdd] at e
    have ly := totalPos (show y ≠ 0 from fun a => hne (.inl a))
    have lz := totalPos (show z ≠ 0 from fun a => hne (.inr a))
    by_cases yp : 0<y i
    · obtain ⟨u,v,hu,hi,hv,eq⟩ := ih (total y) (by omega) hy yp rfl
      exact ⟨u,v+z,hu,hi,S.add hv hz,by rw [←vassoc,eq]⟩
    · rw [va] at pos
      obtain ⟨u,v,hu,hi,hv,eq⟩ := ih (total z) (by omega) hz (by omega) rfl
      exact ⟨u,v+y,hu,hi,S.add hv hy,by rw [←vassoc,eq,vcomm]⟩

theorem multiples (hx : S.has x) (k : Nat) : S.has (fun i => x i * k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero] using S.zero
  | succ k ih =>
    have h := S.add ih hx
    simp only [Nat.mul_succ]
    exact h

theorem unitSpan (h : ∀ i, 0<x i → S.has (ray i 1)) : S.has x := by
  generalize e : total x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases z : x=0
    · rw [z];exact S.zero
    obtain ⟨i,hi⟩ := somePos z
    let y := x-ray i 1
    have ey : y+ray i 1=x := by
      funext k
      by_cases ne : k=i
      · simp [y,ne];omega
      · simp [y,ne]
    have hy : total y < n := by
      have hw := totalPos (rayPos i (by decide : 0<1))
      have hz := congrArg total ey
      rw [totalAdd] at hz; omega
    have hh : ∀ k, 0<y k → S.has (ray k 1) := by
      intro k hk
      apply h
      have := congrFun ey k
      rw [va] at this;omega
    exact ey ▸ S.add (ih _ hy hh rfl) (h i hi)

theorem fill (hx : S.has x) (le : ∀ k, x k ≤ y k)
    (ok : ∀ k, x k < y k → S.has (ray k 1)) : S.has y := by
  have h : S.has (y-x) := S.unitSpan (by intro k hk; apply ok; rw [vs] at hk; omega)
  have e : x+(y-x)=y := by funext k; exact Nat.add_sub_of_le (le k)
  exact e ▸ S.add hx h

theorem unitAtom (h : S.has (ray i 1)) : S.Atom (ray i 1) := by
  refine ⟨h,rayPos i (by decide),?_⟩
  intro y z _ _ eq
  obtain ⟨hy,hz⟩ := partsRay eq
  have := congrFun eq i
  simp at this
  rcases (show y i=0 ∨ z i=0 by omega) with e|e
  · left;rw [asRay hy,e,rayZero]
  · right;rw [asRay hz,e,rayZero]

theorem missingExists : ∃ i, S.Missing i := by
  by_contra h
  apply S.gap
  apply S.unitSpan
  intro i _
  by_contra e
  exact h ⟨i,e⟩

end FG
end BC

-- Axes.lean

namespace BC
namespace FG
variable {d : Nat} {i j k : Fin d} {a b n : Nat} {x y : V d} {T U : NS}
variable (S : FG d)

/-- T is the numerical semigroup on axis i. -/
def On (i : Fin d) (T : NS) : Prop := ∀ a, T.has a ↔ S.has (ray i a)
def Pure (i : Fin d) (x : V d) : Prop := S.Atom x ∧ onRay x i

theorem getAxis (mi : S.Missing i) : ∃ T, S.On i T := by
  obtain ⟨F,gf,top⟩ := greatestNat (P:=fun a => ¬S.has (ray i a)) ⟨1,mi⟩ (S.f i)
    (by intro a h; simpa using S.top h i)
  have pl : ∃ a, 0<a ∧ S.has (ray i a) := by
    refine ⟨S.f i+1,by omega,S.big (i:=i) ?_⟩
    simp
  obtain ⟨m,⟨pm,hm⟩,least⟩ := leastNat pl
  have ne : m≠1 := fun e => mi (by rw [←e]; exact hm)
  refine ⟨⟨fun a => S.has (ray i a), ?_, ?_, m, by omega, hm,
    fun {_} h p => least _ ⟨p,h⟩, F, gf, fun {_} h => top _ h⟩, fun _ => Iff.rfl⟩
  · simp [S.zero]
  · intro a b ha hb
    rw [rayAdd]
    exact S.add ha hb

theorem pureDiff (hx : S.Pure i x) (hy : S.Pure j x) : i=j := by
  by_contra ne
  apply hx.1.2.1
  rw [asRay hx.2,hy.2 i ne,rayZero]

theorem pureExists (i : Fin d) : ∃ a, 0<a ∧ S.Atom (ray i a) := by
  have h : S.has (ray i (S.f i+1)) := S.big (i:=i) (by simp)
  obtain ⟨x,y,hx,hp,_,eq⟩ := S.posAtom (i:=i) h (by simp)
  exact ⟨x i,hp,by rw [←asRay (partsRay eq).1];exact hx⟩

theorem atomPure (h : S.Atom (ray i a)) : S.Pure i (ray i a) :=
  ⟨h,fun _ ne => rayOther ne _⟩

theorem pureNotDuo (hp : S.Pure k x) (ne : i≠j) (ha : 0<a) (hb : 0<b) :
    duo i a j b ≠ x := by
  rw [asRay hp.2]
  exact duoNotRay ne ha hb

theorem hasUnitSet (hi : ∀ k, k≠i → S.has (ray k 1)) (h : x i = 0) : S.has x := by
  apply S.unitSpan
  intro k p
  apply hi
  rintro rfl;omega

theorem fillOne (hi : ∀ k, k≠i → S.has (ray k 1)) (hx : S.has x)
    (h : x i = y i) (le : ∀ k, k≠i → x k ≤ y k) : S.has y := by
  apply S.fill hx
  · intro k
    by_cases e : k=i
    · subst k;omega
    · exact le k e
  · intro k lt
    apply hi
    rintro rfl;omega

theorem fillTwo (hij : i≠j) (hi : ∀ k, k≠i → k≠j → S.has (ray k 1))
    (h : S.has (duo i (x i) j (x j))) : S.has x := by
  apply S.fill h
  · intro k
    by_cases e : k=i
    · simp [e,hij]
    by_cases e' : k=j
    · simp [e',Ne.symm hij]
    · simp [e,e']
  · intro k lt
    apply hi
    · rintro rfl; simp [hij] at lt
    · rintro rfl; simp [Ne.symm hij] at lt

theorem axisAtomOnly (hi : ∀ k, k≠i → S.has (ray k 1))
    (hx : S.Atom x) (hz : x i=0) : ∃ j, j≠i ∧ ray j 1=x := by
  obtain ⟨j,p⟩ := somePos hx.2.1
  have ji : j≠i := by rintro rfl;omega
  have h : S.has (x-ray j 1) := S.hasUnitSet hi (by simp [hz])
  have e : ray j 1+(x-ray j 1)=x := by
    funext k
    by_cases eq : k=j
    · simp [eq];omega
    · simp [eq]
  rcases hx.2.2 _ _ (hi j ji) h e with he|he
  · exact False.elim (rayPos j (by decide : 0<1) he)
  · rw [he,add0] at e;exact ⟨j,ji,e⟩

namespace On
variable {S : FG d} (h : S.On i T)
include h
theorem put (ht : T.has a) : S.has (ray i a) := (h a).mp ht
theorem get (ht : S.has (ray i a)) : T.has a := (h a).mpr ht
theorem miss : S.Missing i := fun t => T.noOne (h.get t)
theorem below : T.F ≤ S.f i := by
  have g : ¬S.has (ray i T.F) := fun u => T.gap (h.get u)
  simpa using S.top g i

theorem atom : S.Atom (ray i a) ↔ T.Atom a := by
  constructor
  · intro ha
    refine ⟨h.get ha.1,Nat.pos_of_ne_zero (fun e => ha.2.1 (by rw [e,rayZero])),?_⟩
    intro u v hu hv e
    have ee : ray i u+ray i v=ray i a := by rw [←rayAdd,e]
    rcases ha.2.2 _ _ (h.put hu) (h.put hv) ee with z|z
    · left;simpa using congrFun z i
    · right;simpa using congrFun z i
  · intro ha
    refine ⟨h.put ha.1,rayPos _ ha.2.1,?_⟩
    intro u v hu hv e
    obtain ⟨ru,rv⟩ := partsRay e
    have tu := h.get (a:=u i) (by rw [← asRay ru];exact hu)
    have tv := h.get (a:=v i) (by rw [← asRay rv];exact hv)
    rcases ha.2.2 _ _ tu tv (by simpa using congrFun e i) with z|z
    · left;rw [asRay ru,z,rayZero]
    · right;rw [asRay rv,z,rayZero]

theorem count (ed : Count S.Atom n) : ∃ p, Count T.Atom p := by
  obtain ⟨k,hk⟩ := ed.pull (ray i) (fun x => x i) (raySame i)
  exact ⟨k,hk.congr (fun _ => h.atom)⟩

theorem pureCount (ht : Count T.Atom n) : Count (S.Pure i) n := by
  apply (ht.map (ray i) (fun _ _ _ _ e => rayInj e)).congr
  intro x
  constructor
  · rintro ⟨a,ha,rfl⟩;exact S.atomPure (h.atom.mpr ha)
  · intro hx
    exact ⟨x i,h.atom.mp (by rw [←asRay hx.2];exact hx.1), (asRay hx.2).symm⟩

theorem project (hi : ∀ k, k≠i → S.has (ray k 1)) (hx : ¬S.has x) : ¬ T.has (x i) :=
  fun hz => hx (S.fillOne hi (h.put hz) (raySame i _) (by intro k ne; simp [ne]))

theorem F_eq (hi : ∀ k, k≠i → S.has (ray k 1)) : S.f i = T.F :=
  Nat.le_antisymm (T.top (h.project hi S.gap)) h.below

end On

/-- Minimal transverse costs for first coordinate one. -/
def Costs (i : Fin d) (A : Fin d → Nat) : Prop :=
  ∀ j, j≠i → 0<A j ∧ S.Atom (duo i 1 j (A j)) ∧
    ∀ b, S.has (duo i 1 j b) → A j ≤ b

theorem costExists (mi : S.Missing i) : ∃ A, S.Costs i A := by
  apply selectOn (P:=fun j => j≠i) (R:=fun j a => 0<a ∧ S.Atom (duo i 1 j a) ∧
    ∀ b, S.has (duo i 1 j b) → a ≤ b)
  intro j ji
  have ij := Ne.symm ji
  have h : S.has (duo i 1 j (S.f j+1)) := S.big (i:=j) (by simp [ji])
  obtain ⟨a,ha,least⟩ := leastNat (P:=fun a => S.has (duo i 1 j a)) ⟨_,h⟩
  have pa : 0<a := Nat.pos_of_ne_zero (by
    intro e
    apply mi
    simpa [e,duo] using ha)
  refine ⟨a,pa,⟨ha,nonzero (i:=i) (by simp [ij]),?_⟩,least⟩
  intro u v hu hv e
  obtain ⟨eu,ev⟩ := partsPlane e
  have u1 := congrFun e i
  have u2 := congrFun e j
  simp [ij] at u1
  simp [ji] at u2
  by_cases z : u i=1
  · have hl := least (u j) (by rw [←z,←asDuo ij eu];exact hu)
    right
    rw [asDuo ij ev,show v i = 0 by omega,show v j = 0 by omega]
    simp [duo]
  · have zv : v i=1 := by omega
    have hl := least (v j) (by rw [←zv,←asDuo ij ev];exact hv)
    left
    rw [asDuo ij eu,show u i = 0 by omega,show u j = 0 by omega]
    simp [duo]

def Bridges (i : Fin d) (A : Fin d → Nat) (x : V d) : Prop :=
  ∃ j, j≠i ∧ duo i 1 j (A j)=x

namespace Costs
variable {S : FG d} {A : Fin d → Nat} (h : S.Costs i A)
include h
theorem pos (ne : j≠i) : 0<A j := (h j ne).1
theorem atom (ne : j≠i) : S.Atom (duo i 1 j (A j)) := (h j ne).2.1
theorem least (ne : j≠i) (ha : S.has (duo i 1 j a)) : A j ≤ a := (h j ne).2.2 _ ha
theorem has (ne : j≠i) : S.has (duo i 1 j (A j)) := (h.atom ne).1
theorem atomOf (hb : Bridges i A x) : S.Atom x := by
  obtain ⟨j,ne,rfl⟩ := hb
  exact h.atom ne
theorem apart (hp : S.Pure k x) (hb : Bridges i A x) : False := by
  obtain ⟨j,ne,rfl⟩ := hb
  exact S.pureNotDuo hp (Ne.symm ne) (by decide : 0<1) (h.pos ne) rfl
theorem count : Count (Bridges i A) (d-1) :=
  (Count.except i).map (fun j => duo i 1 j (A j)) (fun _ ne _ _ e => duoIdx ne e (h.pos ne))
end Costs

end FG
end BC

-- TwoCount.lean

/-! Packing atoms when two coordinate units are missing. -/
namespace BC
variable {d : Nat} {i j k : Fin d} {S : FG d} {T U : NS}
    {A B : Fin d → Nat} {x : V d} {a b : Nat}

namespace FG

def Side (j i : Fin d) (B : Fin d → Nat) (x : V d) : Prop :=
  ∃ k, (k≠j ∧ k≠i) ∧ duo j 1 k (B k)=x

def TwoBase (S : FG d) (i j : Fin d) (A B : Fin d → Nat) (x : V d) : Prop :=
  ((S.Pure i x ∨ S.Pure j x) ∨ Bridges i A x) ∨ Side j i B x

theorem sideBridge (h : Side j i B x) : Bridges j B x := by
  obtain ⟨k,⟨kj,_⟩,e⟩ := h
  exact ⟨k,kj,e⟩

theorem sideZero (ij : i≠j) (h : Side j i B x) : x i=0 := by
  obtain ⟨k,⟨_,ki⟩,rfl⟩ := h
  exact duoO ij (Ne.symm ki) _ _

theorem firstOne (h : Bridges i A x) : x i=1 := by
  obtain ⟨j,n,rfl⟩ := h
  exact duoL (Ne.symm n) _ _

theorem sideCount (ij : i≠j) (cb : S.Costs j B) : Count (Side j i B) (d-2) := by
  have h := (Count.except j).exclude i ij
  rw [show d-1-1=d-2 by omega] at h
  exact h.map (fun k => duo j 1 k (B k)) (fun _ e _ _ w => duoIdx e.1 w (cb.pos e.1))

theorem twoCount {p q : Nat} (ij : i≠j) (t : S.On i T) (u : S.On j U)
    (ca : S.Costs i A) (cb : S.Costs j B) (ct : Count T.Atom p) (cu : Count U.Atom q) :
    Count (S.TwoBase i j A B) (p+q+(d-1)+(d-2)) := by
  have h := (t.pureCount ct).union (u.pureCount cu) (fun _ hi hj => ij (S.pureDiff hi hj))
  apply (h.union ca.count (by
    rintro _ (hp|hp) hb
    · exact ca.apart hp hb
    · exact ca.apart hp hb)).union (sideCount ij cb)
  rintro x ((hp|hp)|h1) hs
  · exact cb.apart hp (sideBridge hs)
  · exact cb.apart hp (sideBridge hs)
  · have := firstOne h1
    have := sideZero ij hs
    omega

theorem twoAtom (ca : S.Costs i A) (cb : S.Costs j B) (h : S.TwoBase i j A B x) :
    S.Atom x := by
  rcases h with ((h|h)|h)|h
  · exact h.1
  · exact h.1
  · exact ca.atomOf h
  · exact cb.atomOf (sideBridge h)

theorem disjointRay (ki : k≠i) (kj : k≠j) (ca : S.Costs i A) (cb : S.Costs j B)
    (hp : S.Pure k x) : ¬ S.TwoBase i j A B x := by
  rintro (((h|h)|h)|h)
  · exact ki (S.pureDiff hp h)
  · exact kj (S.pureDiff hp h)
  · exact ca.apart hp h
  · exact cb.apart hp (sideBridge h)

theorem onlyBaseInPlane (ij : i≠j) (ha : 0<a) (hb : 0<b)
    (h : S.TwoBase i j A B (duo i a j b)) : a=1 ∧ b=A j := by
  rcases h with ((p|p)|h)|s
  · exact False.elim (S.pureNotDuo p ij ha hb rfl)
  · exact False.elim (S.pureNotDuo p ij ha hb rfl)
  · obtain ⟨k,ki,e⟩ := h
    have eq := duoIdx (Ne.symm ij) e.symm hb
    subst k
    have ei := congrFun e i
    have ej := congrFun e j
    simp [ij] at ei
    simp [Ne.symm ij] at ej
    exact ⟨ei.symm,ej.symm⟩
  · have := sideZero ij s
    simp [ij] at this;omega

def UnitsOff (S : FG d) (i j : Fin d) : Prop :=
  ∀ k, k≠i → k≠j → S.has (ray k 1)

def Double (S : FG d) (i j : Fin d) : Prop :=
  ∃ a b, S.Atom (duo i 1 j a) ∧ S.Atom (duo i 1 j b) ∧ a≠b

structure ForcedTwo (S : FG d) (i j : Fin d) (T U : NS) : Prop where
  left : Count T.Atom 2
  right : Count U.Atom 2
  strip : ∀ a b, 0<a → 0<b → S.Atom (duo i a j b) → a=1

/-- Without a second cost on the first strip, one explicit gap lies beyond U.F. -/
theorem beyond (ij : i≠j) (t : S.On i T) (u : S.On j U)
    (no : ¬S.Double i j) : U.F < S.f j := by
  obtain ⟨A,ca⟩ := S.costExists t.miss
  have ji := Ne.symm ij
  have pa := ca.pos ji
  have bad : ¬S.has (duo i 1 j (A j+U.F)) := by
    intro hx
    obtain ⟨w,z,hw,wp,hz,e⟩ := S.posAtom (i:=i) hx (by simp [ij])
    obtain ⟨pw,pz⟩ := partsPlane e
    have ei := congrFun e i
    have ej := congrFun e j
    simp [ij] at ei
    simp [ji] at ej
    have hit : S.Atom (duo i 1 j (w j)) := by
      rw [←show w i=1 by omega,←asDuo ij pw]
      exact hw
    have eq : w j=A j := by
      by_contra hn
      exact no ⟨_,_,hit,ca.atom ji,hn⟩
    apply U.gap
    apply u.get
    rw [asDuo ij pz,show z i=0 by omega,show z j=U.F by omega] at hz
    simpa [duo] using hz
  have le := S.top bad j
  simp [ji] at le
  omega

/-- If all the coordinate summands lie in a submonoid then so does their sum. -/
theorem byRays (h : ∀ i, S.has (ray i (x i))) : S.has x := by
  generalize e : total x=n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases z : x=0
    · rw [z];exact S.zero
    obtain ⟨i,hi⟩ := somePos z
    let y := x-ray i (x i)
    have eq : ray i (x i)+y=x := by
      funext k
      by_cases ki : k=i <;> simp [y,ki]
    have sm : total y<n := by
      have := congrArg total eq
      rw [totalAdd] at this
      have := totalPos (rayPos i hi)
      omega
    have sub : ∀ k, S.has (ray k (y k)) := by
      intro k
      by_cases ki : k=i
      · simp [y,ki,S.zero]
      · simpa [y,ki] using h k
    rw [←eq]
    exact S.add (h i) (ih _ sm sub rfl)

/-- A gap has at least one coordinate that is a gap on its own axis. -/
theorem badCoordinate (S : FG d) : ∃ j, S.Missing j ∧ ¬ S.has (ray j (S.f j)) := by
  have n : ¬∀ j, S.has (ray j (S.f j)) := fun h => S.gap (byRays h)
  obtain ⟨j,hj⟩ := Classical.not_forall.mp n
  refine ⟨j,?_,hj⟩
  intro unit
  apply hj
  apply S.unitSpan
  intro k pos
  by_cases kj : k=j
  · rwa [kj]
  · simp [kj] at pos

/-- Once a strip is doubled, the lower bound is 3d. Equality leaves
just one atom on each axis away from the distinguished plane. -/
theorem packed {E : Nat} (ed : Count S.Atom E) (lim : E≤3*d)
    (ij : i≠j) (t : S.On i T) (u : S.On j U) (dbl : S.Double i j) :
    E=3*d ∧ S.UnitsOff i j ∧ S.ForcedTwo i j T U := by
  obtain ⟨A,ca⟩ := S.costExists t.miss
  obtain ⟨B,cb⟩ := S.costExists u.miss
  obtain ⟨p,ct⟩ := t.count ed
  obtain ⟨q,cu⟩ := u.count ed
  have mp := T.minGen ct
  have mq := U.minGen cu
  have base := twoCount ij t u ca cb ct cu
  obtain ⟨a,b,ha,hb,ne⟩ := dbl
  have ex : ∃ c, S.Atom (duo i 1 j c) ∧ c≠A j := by
    by_cases e : a=A j
    · exact ⟨b,hb,by omega⟩
    · exact ⟨a,ha,e⟩
  obtain ⟨c,hc,cc⟩ := ex
  have pc : 0<c := Nat.lt_of_lt_of_le (ca.pos (Ne.symm ij)) (ca.least (Ne.symm ij) hc.1)
  have full := base.addOne (duo i 1 j c)
    (fun he => cc (onlyBaseInPlane ij (by decide) pc he).2)
  have sub : ∀ x, (S.TwoBase i j A B x ∨ x=duo i 1 j c) → S.Atom x := by
    rintro x (h|rfl)
    · exact twoAtom ca cb h
    · exact hc
  have rem := ed.diff full sub
  have idx := (Count.except i).exclude j (Ne.symm ij)
  have dis : ∀ {k x}, k≠i → k≠j → S.Pure k x →
      S.Atom x ∧ ¬(S.TwoBase i j A B x ∨ x=duo i 1 j c) := by
    intro k x ki kj hp
    refine ⟨hp.1,?_⟩
    rintro (h|he)
    · exact disjointRay ki kj ca cb hp h
    · exact S.pureNotDuo hp ij (by decide) pc he.symm
  have choices : ∀ k, (k≠i ∧ k≠j) → ∃ a, S.Atom (ray k a) := by
    intro k _
    obtain ⟨r,_,hr⟩ := S.pureExists k
    exact ⟨r,hr⟩
  obtain ⟨g,hg⟩ := selectOn choices
  have sel := idx.map (fun k => ray k (g k)) (by
    intro k nk l nl e
    change ray k (g k)=ray l (g l) at e
    exact S.pureDiff (S.atomPure (hg k nk)) (e.symm ▸ S.atomPure (hg l nl)))
  have inc : ∀ x, (∃ k, (k≠i ∧ k≠j) ∧ ray k (g k)=x) →
      S.Atom x ∧ ¬(S.TwoBase i j A B x ∨ x=duo i 1 j c) := by
    rintro _ ⟨k,h,rfl⟩
    exact dis h.1 h.2 (S.atomPure (hg _ h))
  have lb := sel.le rem inc
  have dd : 2≤d := by omega
  have le := full.le ed sub
  have exactN : E-(p+q+(d-1)+(d-2)+1)=d-1-1 := by omega
  rw [exactN] at rem
  have sat := sel.saturate rem inc
  refine ⟨by omega,?_,by rwa [show 2=p by omega], by rwa [show 2=q by omega],?_⟩
  · intro k ki kj
    by_contra mk
    obtain ⟨W,w⟩ := S.getAxis (i:=k) mk
    obtain ⟨n,cn⟩ := w.count ed
    have min := W.minGen cn
    have small := cn.le (Count.singleton (g k)) (by
      intro r hr
      have hh := S.atomPure (w.atom.mpr hr)
      obtain ⟨l,nl,el⟩ := sat _ (dis ki kj hh)
      change ray l (g l)=ray k r at el
      have kl := S.pureDiff hh (el ▸ S.atomPure (hg l nl))
      subst l;exact rayInj el.symm)
    omega
  · intro x y xp yp atom
    by_cases h : S.TwoBase i j A B (duo i x j y)
    · exact (onlyBaseInPlane ij xp yp h).1
    by_cases e : duo i x j y=duo i 1 j c
    · simpa [ij] using congrFun e i
    obtain ⟨k,_,ek⟩ := sat _ ⟨atom,fun H => H.elim h e⟩
    exact False.elim (duoNotRay ij xp yp ek.symm)

end FG
end BC

-- TwoMissing.lean

namespace BC.FG
variable {d : Nat} {i j : Fin d} {S : FG d} {T U : NS}

theorem diagHas (ij : i≠j) (_t : S.On i T) (u : S.On j U)
    (force : S.ForcedTwo i j T U) : S.has (duo i 1 j 1) ∧ ¬ S.Double j i := by
  have step : ∀ a, S.Atom (duo j 1 i a) → a=1 := by
    intro a ha
    have ap : 0<a := Nat.pos_of_ne_zero (by
      intro z
      apply u.miss
      simpa [duo,z] using ha.1)
    rw [duoSwap] at ha
    exact force.strip _ _ ap (by decide) ha
  constructor
  · obtain ⟨A,ca⟩ := S.costExists u.miss
    have e := step (A i) (ca.atom ij)
    rw [duoSwap]
    simpa [e] using ca.has ij
  · rintro ⟨a,b,ha,hb,ne⟩
    exact ne ((step a ha).trans (step b hb).symm)

theorem translateDuo (t : S.On i T) (u : S.On j U)
    (sg : S.has (duo i 1 j 1)) (a b n : Nat) (ta : T.has a) (ub : U.has b) :
    S.has (duo i (a+n) j (b+n)) := by
  induction n with
  | zero => exact S.add (t.put ta) (u.put ub)
  | succ n ih =>
    rw [show a+n.succ=a+n+1 by omega,show b+n.succ=b+n+1 by omega,duoAdd]
    exact S.add ih sg

theorem evenMember {T : NS} (two : T.has 2) (a : Nat) (even : a%2=0) : T.has a := by
  have e := Nat.mod_add_div a 2
  rw [even,Nat.zero_add] at e
  exact e ▸ T.mult two (a/2)

theorem sameParity (t : S.On i T) (u : S.On j U) (sg : S.has (duo i 1 j 1))
    (tt : T.has 2) (uu : U.has 2) {a b : Nat} (same : a%2=b%2) :
    S.has (duo i a j b) := by
  by_cases e : a%2=0
  · exact S.add (t.put (evenMember tt a e)) (u.put (evenMember uu b (by omega)))
  have h := translateDuo t u sg (a-1) (b-1) 1
    (evenMember tt _ (by omega)) (evenMember uu _ (by omega))
  rwa [show a-1+1=a by omega,show b-1+1=b by omega] at h

theorem twoOriented (ij : i≠j) (t : S.On i T) (u : S.On j U)
    (rest : S.UnitsOff i j) (force : S.ForcedTwo i j T U) : S.Sym := by
  have ji := Ne.symm ij
  obtain ⟨sg,no⟩ := diagHas ij t u force
  have fi := beyond ji u t no
  have fj : S.f j = U.F := by
    apply Nat.le_antisymm _ u.below
    by_contra e
    exact S.gap (S.fillTwo ij rest
      (S.add (t.put (T.big fi)) (u.put (U.big (by omega)))))
  have g1 := U.reflect2 force.right U.noOne
  have f1 := T.reflect2 force.left T.noOne
  have fp := T.Fpos
  have gp := U.Fpos
  have fe : S.f i=T.F+1 := by
    by_contra e
    apply S.gap
    apply S.fillTwo ij rest
    have h := translateDuo t u sg (S.f i-1) (U.F-1) 1 (T.big (by omega)) g1
    rwa [show S.f i-1+1=S.f i by omega, show U.F-1+1=S.f j by omega] at h
  intro x hx
  have xi := S.top hx.1 i
  have xj := S.top hx.1 j
  apply S.reflect hx
  apply S.fillTwo ij rest
  simp only [vs,fe,fj]
  by_cases ug : U.F=1
  · by_cases z : x j=0
    · have hgap : ¬T.has (x i) := fun h =>
        hx.1 (S.fillTwo ij rest (S.add (t.put h) (u.put (by rw [z];exact U.zero))))
      have le := T.top hgap
      have h := translateDuo t u sg _ 0 1 (T.reflect2 force.left hgap) U.zero
      rwa [show T.F-x i+1=T.F+1-x i by omega,show 0+1=U.F-x j by omega] at h
    have hT : T.has (T.F+1-x i) := by
      by_contra e
      have le := T.top e
      have h := translateDuo t u sg _ 0 1 (T.reflect2 force.left e) U.zero
      rw [show T.F-(T.F+1-x i)+1=x i by omega,show 0+1=x j by omega] at h
      exact hx.1 (S.fillTwo ij rest h)
    exact S.add (t.put hT) (u.put (by rw [show U.F-x j=0 by omega];exact U.zero))
  have u2 : U.has 2 := by
    by_contra e
    have h := translateDuo t u sg _ _ 2 f1 (U.reflect2 force.right e)
    rw [show T.F-1+2=S.f i by omega,show U.F-2+2=S.f j by omega] at h
    exact S.gap (S.fillTwo ij rest h)
  have uodd : U.F%2≠0 := fun e => U.gap (evenMember u2 _ e)
  have t2 : T.has 2 := by
    by_contra e
    have h := translateDuo t u sg _ (U.F-3) 3 (T.reflect2 force.left e)
      (evenMember u2 _ (by omega))
    have := T.top e
    rw [show T.F-2+3=S.f i by omega,show U.F-3+3=S.f j by omega] at h
    exact S.gap (S.fillTwo ij rest h)
  have todd : T.F%2≠0 := fun e => T.gap (evenMember t2 _ e)
  have diff : x i%2≠x j%2 :=
    fun e => hx.1 (S.fillTwo ij rest (sameParity t u sg t2 u2 e))
  exact sameParity t u sg t2 u2 (by omega)

theorem twoMissing {E : Nat} (ed : Count S.Atom E) (lim : E≤3*d)
    (ij : i≠j) (mi : S.Missing i) (mj : S.Missing j) : E=3*d ∧ S.Sym := by
  obtain ⟨k,mk,hk⟩ := S.badCoordinate
  obtain ⟨l,lk,ml⟩ : ∃ l, l≠k ∧ S.Missing l := by
    by_cases h : i=k
    · exact ⟨j,by omega,mj⟩
    · exact ⟨i,h,mi⟩
  obtain ⟨T,t⟩ := S.getAxis ml
  obtain ⟨U,u⟩ := S.getAxis mk
  have dbl : S.Double l k := by
    by_contra no
    exact hk (u.put (U.big (beyond lk t u no)))
  obtain ⟨size,rest,force⟩ := packed ed lim lk t u dbl
  exact ⟨size,twoOriented lk t u rest force⟩

end BC.FG

-- OneBase.lean

/-! One missing coordinate, called i. The height in a transverse plane j
is bounded by cap j = f j + 1. The code uses inequalities on columns
directly, without computing their minimum heights. -/
namespace BC.FG
variable {d p E : Nat} {i j k : Fin d} {S : FG d} {T : NS}
  {A : Fin d → Nat} {x y : V d} {a b r s v w : Nat}

def Units (i : Fin d) (x : V d) : Prop := ∃ j, j≠i ∧ ray j 1=x
def Base (S : FG d) (i : Fin d) (A : Fin d → Nat) (x : V d) : Prop :=
  (S.Pure i x ∨ Units i x) ∨ Bridges i A x
def Extra (S : FG d) (i : Fin d) (A : Fin d → Nat) (x : V d) : Prop :=
  S.Atom x ∧ ¬ S.Base i A x
def Regular (S : FG d) (i : Fin d) (A : Fin d → Nat) (j : Fin d) : Prop :=
  ∀ x, S.Extra i A x → onPlane x i j → False
def cap (S : FG d) (j : Fin d) := S.f j + 1

structure One (S : FG d) (i : Fin d) (T : NS) (A : Fin d → Nat) (p E : Nat) : Prop where
  ed : Count S.Atom E
  hi : ∀ k, k≠i → S.has (ray k 1)
  ax : S.On i T
  cost : S.Costs i A
  ct : Count T.Atom p

theorem duoplane (i j : Fin d) (a b : Nat) : onPlane (duo i a j b) i j :=
  fun _ ni nj => duoO ni nj _ _

theorem bridgePlane (h : Bridges i A (duo i a j b)) (ji : j≠i) (bp : 0<b) :
    a=1 ∧ b=A j := by
  obtain ⟨k,_,e⟩ := h
  have eq := duoIdx ji e.symm bp
  subst k
  have ei := congrFun e i
  have ej := congrFun e j
  exact ⟨by simpa [Ne.symm ji] using ei.symm,by simpa [ji] using ej.symm⟩

theorem atCap (S : FG d) (ji : j≠i) (a : Nat) :
    S.has (duo i a j (S.cap j)) := S.big (i:=j) (by simp [ji,cap])

namespace One
variable (C : S.One i T A p E)
include C

theorem baseCount : Count (S.Base i A) (p+(d-1)+(d-1)) := by
  have hU : Count (Units i) (d-1) :=
    (Count.except i).map (fun j => ray j 1) (fun _ _ _ _ e => rayIdx e (by decide))
  have u : ∀ x, Units i x → ∃ j, j≠i ∧ S.Pure j x := by
    rintro x ⟨j,ji,rfl⟩
    exact ⟨j,ji,S.atomPure (S.unitAtom (C.hi _ ji))⟩
  apply ((C.ax.pureCount C.ct).union hU (by
    intro x hp hu
    obtain ⟨j,ne,hj⟩ := u x hu
    exact ne (S.pureDiff hj hp))).union C.cost.count
  rintro x (h|h) hb
  · exact C.cost.apart h hb
  · obtain ⟨j,_,hj⟩ := u x h
    exact C.cost.apart hj hb

theorem baseAtom (h : S.Base i A x) : S.Atom x := by
  rcases h with (h|⟨j,ji,rfl⟩)|h
  · exact h.1
  · exact S.unitAtom (C.hi _ ji)
  · exact C.cost.atomOf h

theorem sizes : 2≤p ∧ p≤T.m ∧ p+2*(d-1)≤E := by
  have h := C.baseCount.le C.ed (fun _ => C.baseAtom)
  exact ⟨T.minGen C.ct,T.genBound C.ct,by omega⟩

theorem extras : Count (S.Extra i A) (E-(p+2*(d-1))) := by
  rw [show p+2*(d-1)=p+(d-1)+(d-1) by omega]
  exact C.ed.diff C.baseCount (fun _ => C.baseAtom)

omit C in
theorem transPos (e : S.Extra i A x) : ∃ j, j≠i ∧ 0<x j := by
  by_contra h
  apply e.2
  exact .inl (.inl ⟨e.1,fun j ne => Nat.eq_zero_of_not_pos (fun pos => h ⟨j,ne,pos⟩)⟩)

theorem someRegular (hd : E-(p+2*(d-1)) < d-1) : ∃ j, j≠i ∧ S.Regular i A j := by
  by_contra no
  have W : ∀ j, j≠i → ∃ x, S.Extra i A x ∧ onPlane x i j := by
    intro j ji
    by_contra h
    exact no ⟨j,ji,fun x e t => h ⟨x,e,t⟩⟩
  haveI : Nonempty (V d) := ⟨0⟩
  have hle := (Count.except i).upperBy C.extras (fun j x => onPlane x i j) W (by
    intro j _ k _ x e pj pk
    obtain ⟨l,li,z⟩ := transPos e
    have lj : l=j := by by_contra u;have := pj l li u;omega
    have lk : l=k := by by_contra u;have := pk l li u;omega
    exact lj.symm.trans lk)
  omega

theorem twoRegular (hd : E-(p+2*(d-1)) < d-2) :
    ∃ j k, j≠i ∧ k≠i ∧ k≠j ∧ S.Regular i A j ∧ S.Regular i A k := by
  obtain ⟨j,ji,rj⟩ := C.someRegular (by omega)
  by_contra no
  have W : ∀ k, k≠i ∧ k≠j → ∃ x, S.Extra i A x ∧ onPlane x i k := by
    intro k ks
    by_contra h
    exact no ⟨j,k,ji,ks.1,ks.2,rj,fun x e t => h ⟨x,e,t⟩⟩
  haveI : Nonempty (V d) := ⟨0⟩
  have hle := ((Count.except i).exclude j ji).upperBy C.extras (fun k x => onPlane x i k) W (by
    intro k _ k' _ x e pk pk'
    obtain ⟨l,li,z⟩ := transPos e
    have lk : l=k := by by_contra u;have := pk l li u;omega
    have lk' : l=k' := by by_contra u;have := pk' l li u;omega
    exact lk.symm.trans lk')
  omega

theorem fi : S.f i = T.F := C.ax.F_eq C.hi

theorem axisFill (h : T.has (x i)) : S.has x :=
  S.fillOne C.hi (C.ax.put h) (raySame i _) (by intro k ne; simp [ne])

theorem fit (ji : j≠i) (g : S.has (duo i a j b)) (ht : T.has s)
    (eq : a+s=x i) (le : b≤x j) : S.has x := by
  apply S.fillOne C.hi (S.add g (C.ax.put ht))
  · simpa [Ne.symm ji] using eq
  intro k ne
  by_cases e : k=j
  · simpa [e,ji] using le
  · simp [ne,e]

theorem forceCap (ji : j≠i) (g : S.has (duo i a j b)) (ht : T.has s)
    (eq : a+s=T.F) : S.cap j≤b := by
  by_contra e
  unfold cap at e
  exact S.gap (C.fit ji g ht (eq.trans C.fi.symm) (by omega))

theorem minCap (ji : j≠i) : A j ≤ S.cap j := C.cost.least ji (S.atCap ji 1)

theorem steps (ji : j≠i) (r : Nat) : S.has (duo i r j (r*A j)) := by
  induction r with
  | zero => simpa [duo] using S.zero
  | succ r ih =>
    have h := S.add ih (C.cost.has ji)
    rw [←duoAdd,←Nat.succ_mul] at h
    exact h

theorem gapBudget (ji : j≠i) (hx : ¬S.has x) :
    x j < (x i % T.m)*A j := by
  by_contra h
  exact hx (C.fit ji (C.steps ji _) (T.mult T.hm (x i/T.m))
    (Nat.mod_add_div _ _) (by omega))

theorem resGap (ji : j≠i) (hx : ¬ S.has x) (mem : S.has (duo i (x i%T.m) j b)) :
    x j < b := by
  by_contra e
  exact hx (C.fit ji mem (T.mult T.hm (x i/T.m)) (Nat.mod_add_div _ _) (by omega))

theorem capBound (ji : j≠i) : S.cap j ≤ (T.F%T.m)*A j := by
  have h := C.gapBudget ji S.gap
  rw [C.fi] at h
  exact h

theorem planeAtom (ji : j≠i) (ha : S.Atom (duo i a j b)) (ap : 0<a) (al : a<T.m) :
    (a=1 ∧ b=A j) ∨ (2≤a ∧ 0<b ∧ S.Extra i A (duo i a j b)) := by
  have ij := Ne.symm ji
  have bp : 0<b := Nat.pos_of_ne_zero (by
    intro e
    apply T.small ap al
    apply C.ax.get
    simpa [duo,e] using ha.1)
  by_cases e : a=1
  · subst a
    have ba := C.cost.least ji ha.1
    have eq : duo i 1 j (A j)+ray j (b-A j)=duo i 1 j b := by
      unfold duo
      rw [vassoc,←rayAdd,Nat.add_sub_of_le ba]
    have mem : S.has (ray j (b-A j)) := S.hasUnitSet C.hi (by simp [ij])
    rcases ha.2.2 _ _ (C.cost.has ji) mem eq with z|z
    · exact False.elim ((C.cost.atom ji).2.1 z)
    · have := congrFun z j
      simp at this
      exact .inl ⟨rfl,by omega⟩
  right
  refine ⟨by omega,bp,ha,?_⟩
  rintro ((h|⟨k,_,he⟩)|h)
  · exact S.pureNotDuo h ij ap bp rfl
  · exact duoNotRay ij ap bp he.symm
  · exact e (bridgePlane h ji bp).1

theorem smallSplit (ji : j≠i) (g : S.has (duo i a j b)) (ap : 0<a) (al : a<T.m) :
    ∃ r v s w, a=r+s ∧ b=v+w ∧ S.has (duo i s j w) ∧
      ((r=1 ∧ v=A j) ∨ (2≤r ∧ 0<v ∧ S.Extra i A (duo i r j v))) := by
  have ij := Ne.symm ji
  obtain ⟨u,z,hu,up,hz,e⟩ := S.posAtom (i:=i) g (by simpa [ij])
  obtain ⟨ou,oz⟩ := partsPlane e
  have ei := congrFun e i
  have ej := congrFun e j
  simp [ij] at ei
  simp [ji] at ej
  refine ⟨u i,u j,z i,z j,ei.symm,ej.symm,by rw [←asDuo ij oz];exact hz,?_⟩
  apply C.planeAtom ji _ up (by omega)
  rw [←asDuo ij ou]
  exact hu

theorem lowCost (ji : j≠i) (reg : S.Regular i A j) (g : S.has (duo i a j b))
    (al : a<T.m) : a*A j ≤ b := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    obtain ⟨r,v,s,w,ei,ej,hw,step⟩ := C.smallSplit ji g (by omega) al
    rcases step with ⟨e,u⟩|⟨_,_,ext⟩
    · have h := ih (b:=w) (by rwa [show a=s by omega]) (by omega)
      rw [Nat.succ_mul]
      omega
    · exact False.elim (reg _ ext (duoplane _ _ _ _))

theorem capLower (ji : j≠i) (reg : S.Regular i A j) (al : a<T.m) :
    a*A j ≤ S.cap j := C.lowCost ji reg (S.atCap ji a) al

end One
end BC.FG

-- AxisReflection.lean

namespace BC.FG.One
variable {d p E : Nat} {i j k : Fin d} {S : FG d} {T : NS}
    {A : Fin d → Nat} {x : V d} {a b m : Nat} (C : S.One i T A p E)
include C

theorem extraGap (e : S.Extra i A x) : ¬ T.has (x i) := by
  intro h
  by_cases z : x i=0
  · exact e.2 (.inl (.inr (S.axisAtomOnly C.hi e.1 z)))
  have hu : S.has (x-ray i (x i)) := S.hasUnitSet C.hi (by simp)
  have eq : ray i (x i)+(x-ray i (x i))=x := by
    funext k
    by_cases ne : k=i
    · simp [ne]
    · simp [ne]
  rcases e.1.2.2 _ _ (C.ax.put h) hu eq with zz|zz
  · exact rayPos i (Nat.pos_of_ne_zero z) zz
  · rw [zz,add0] at eq
    apply e.2
    apply Or.inl
    apply Or.inl
    refine ⟨e.1,?_⟩
    intro k ne
    simpa [ne] using (congrFun eq k).symm

theorem extraBelow (e : S.Extra i A x) (h : T.has (x i-1)) (ji : j≠i) :
    x j < A j := by
  by_contra le
  have nn := C.extraGap e
  have xp : 0<x i := Nat.pos_of_ne_zero (fun z => nn (z ▸ T.zero))
  have ij := Ne.symm ji
  let w := duo i 1 j (A j)
  have hw : S.has w := C.cost.has ji
  have hz : S.has (x-w) := C.axisFill (by simpa [w,ij] using h)
  have eq : w+(x-w)=x := by
    funext k
    by_cases ki : k=i
    · simp [w,ki,ij];omega
    by_cases kj : k=j
    · simp [w,kj,ji];omega
    · simp [w,ki,kj]
  rcases e.1.2.2 _ _ hw hz eq with z|z
  · exact (C.cost.atom ji).2.1 z
  · rw [z,add0] at eq
    exact e.2 (.inr ⟨j,ji,eq⟩)

theorem twoAxis (h : p=2) : (E=2*d ∨ 3*d-1≤E) ∧ S.Sym := by
  have hc : Count T.Atom 2 := h ▸ C.ct
  have refl : ∀ y, ¬T.has (y i) → S.has (S.f-y) := by
    intro y hy
    apply C.axisFill
    rw [vs,C.fi]
    exact T.reflect2 hc hy
  refine ⟨?_,fun x hx => S.reflect hx (refl x (C.ax.project C.hi hx.1))⟩
  have := C.sizes
  have := i.isLt
  by_contra large
  obtain ⟨j,ji,reg⟩ := C.someRegular (by omega)
  have hm : T.m=2 := by
    have ht := T.reflect2 hc T.noOne
    have fp := T.Fpos
    have le := C.forceCap ji (C.cost.has ji) ht (by omega)
    have := T.m2
    by_contra e
    have low := C.capLower ji reg (a:=2) (by omega)
    have := C.cost.pos ji
    omega
  obtain ⟨y,ey⟩ := C.extras.exists_of_pos (by omega)
  have yg := C.extraGap ey
  have one : y i%T.m=1 := by
    have := T.resPos yg
    have := Nat.mod_lt (y i) T.mpos
    omega
  have ym : T.has (y i-1) := by
    have mod := Nat.mod_add_div (y i) T.m
    rw [show y i-1=T.m*(y i/T.m) by omega]
    exact T.mult T.hm _
  have le : ∀ l, y l≤S.f l := by
    intro l
    by_cases li : l=i
    · rw [li,C.fi];exact T.top yg
    · have := C.extraBelow ey ym li
      have q := C.minCap li
      unfold cap at q
      omega
  apply S.gap
  have eq : y+(S.f-y)=S.f := by funext l; exact Nat.add_sub_of_le (le l)
  rw [←eq]
  exact S.add ey.1.1 (refl _ yg)

theorem conflict (ji : j≠i) (ki : k≠i) (kj : k≠j)
    (hj : a*A j < S.cap j) (hk : b*A k < S.cap k)
    (ht : T.has m) (eq : a+b+m=T.F) : False := by
  unfold cap at hj hk
  apply S.gap
  apply S.fillOne C.hi (S.add (S.add (C.steps ji a) (C.steps ki b)) (C.ax.put ht))
  · simpa [Ne.symm ji,Ne.symm ki,C.fi] using eq
  intro l li
  by_cases lj : l=j
  · simp [lj,ji,Ne.symm kj];omega
  by_cases lk : l=k
  · simp [lk,ki,kj];omega
  · simp [li,lj,lk]

/-- At a plane with just the compulsory mixed atom, the last axis gap
has the largest possible residue. -/
theorem terminal (ji : j≠i) (reg : S.Regular i A j) :
    T.F%T.m=T.m-1 ∧ (T.m-1)*A j ≤ S.cap j := by
  have := T.mpos
  have lo := C.capLower ji reg (a:=T.m-1) (by omega)
  have ge := Nat.le_of_mul_le_mul_right (Nat.le_trans lo (C.capBound ji)) (C.cost.pos ji)
  have := Nat.mod_lt T.F T.mpos
  exact ⟨by omega,lo⟩

/-- One such plane already gives symmetry in the full dimension. -/
theorem regularSym (ji : j≠i) (reg : S.Regular i A j) : S.Sym := by
  obtain ⟨last,lo⟩ := C.terminal ji reg
  have eqq : T.m-1+T.m*(T.F/T.m)=T.F := by
    rw [←last];exact Nat.mod_add_div _ _
  intro x hx
  have le := T.top (C.ax.project C.hi hx.1)
  have lx := Nat.mod_lt (x i) T.mpos
  have ld := Nat.mod_add_div (x i) T.m
  have q : x i/T.m ≤ T.F/T.m := by
    apply (Nat.le_div_iff_mul_le T.mpos).mpr
    rw [Nat.mul_comm]
    omega
  have qm := Nat.mul_le_mul_left T.m q
  apply S.reflect hx
  apply C.fit ji (C.steps ji (T.m-1-x i%T.m)) (T.mult T.hm (T.F/T.m-x i/T.m))
  · rw [vs,C.fi,Nat.mul_sub T.m]
    omega
  · unfold cap at lo
    have hgap := C.gapBudget ji hx.1
    rw [vs,Nat.sub_mul]
    omega

/-- For multiplicity ≥3, two such planes would put f in the monoid. -/
theorem lower (p3 : 3≤p) : 3*d-1≤E := by
  have size := C.sizes
  have := i.isLt
  by_contra bad
  obtain ⟨j,k,ji,ki,kj,rj,rk⟩ := C.twoRegular (by omega)
  obtain ⟨last,lo⟩ := C.terminal ji rj
  have ko := (C.terminal ki rk).2
  have eqq : T.m-1+T.m*(T.F/T.m)=T.F := by
    rw [←last];exact Nat.mod_add_div _ _
  apply C.conflict ji ki kj (a:=T.m-2) (b:=1) _ _ (T.mult T.hm (T.F/T.m)) (by omega)
  · have := Nat.mul_lt_mul_of_pos_right (show T.m-2<T.m-1 by omega) (C.cost.pos ji)
    omega
  · have := Nat.mul_lt_mul_of_pos_right (show 1<T.m-1 by omega) (C.cost.pos ki)
    omega

theorem noRegularCount (ns : ¬S.Sym) (p3 : 3≤p) (lim : E≤3*d) : E=3*d ∧ p=3 := by
  have := i.isLt
  have := C.sizes
  by_contra bad
  obtain ⟨j,ji,reg⟩ := C.someRegular (by omega)
  exact ns (C.regularSym ji reg)

end BC.FG.One

-- ThreeMain.lean

namespace BC.FG.One
variable {d : Nat} {i j k : Fin d} {S : FG d} {T : NS} {A B : Fin d → Nat}
    {x : V d} {u v a b : Nat} (C : S.One i T A 3 (3*d))
include C

theorem twoLE : 2≤T.F := T.top (T.small (by decide : 0<2) C.sizes.2.1)

theorem oneGap (ji : j≠i) (big : 2*A j≤S.cap j) : ¬T.has (T.F-1) := by
  intro h
  have pos := C.cost.pos ji
  have := C.twoLE
  have := C.forceCap ji (C.cost.has ji) h (by omega)
  omega

theorem reflected (ji : j≠i) (big : 2*A j≤S.cap j) : S.Sym := by
  have h := C.oneGap ji big
  intro x hx
  have gx := C.ax.project C.hi hx.1
  have le := T.top gx
  apply S.reflect hx
  by_cases tf : T.has (T.F-x i)
  · apply C.axisFill
    rwa [vs,C.fi]
  have r := (T.reflect3 C.ct h gx).resolve_left tf
  have xj : x j < A j := by
    by_contra low
    rcases T.reflect3 C.ct h tf with ht|⟨_,ht⟩
    · exact gx (by rwa [show T.F-(T.F-x i)=x i by omega] at ht)
    · have xip : 0<x i := Nat.pos_of_ne_zero (fun e => gx (e ▸ T.zero))
      exact hx.1 (C.fit ji (C.cost.has ji) ht (by omega) (by omega))
  apply C.fit ji (C.cost.has ji) r.2
  · rw [vs,C.fi]; omega
  · unfold cap at big
    rw [vs];omega

theorem needTwo (ji : j≠i) (h : S.has (duo i 2 j v)) (low : v<2*A j) :
    ∃ b, 0<b ∧ b≤v ∧ S.Extra i A (duo i 2 j b) := by
  obtain ⟨r,c,s,w,er,ev,hg,case⟩ := C.smallSplit ji h (by decide) C.sizes.2.1
  rcases case with ⟨r1,c1⟩|⟨r2,cp,he⟩
  · rw [show s=1 by omega] at hg
    have := C.cost.least ji hg
    omega
  · exact ⟨c,cp,by omega,by rwa [show 2=r by omega]⟩

/-- There is room for just one extra mixed atom in each plane. -/
def Second (S : FG d) (i : Fin d) (A B : Fin d → Nat) : Prop :=
  ∀ j, j≠i → 0<B j ∧ B j ≤ S.cap j ∧ S.cap j < 2*A j ∧ S.Extra i A (duo i 2 j (B j))

theorem secondExists (ns : ¬ S.Sym) : ∃ B, Second S i A B := by
  apply selectOn (P:=fun j => j≠i) (R:=fun j b => 0<b ∧ b≤S.cap j ∧
    S.cap j < 2*A j ∧ S.Extra i A (duo i 2 j b))
  intro j ji
  have low : S.cap j < 2*A j := by
    by_contra h
    exact ns (C.reflected ji (by omega))
  obtain ⟨b,hb,bl,e⟩ := C.needTwo ji (S.atCap ji _) low
  exact ⟨b,hb,bl,low,e⟩

theorem extraForm (cost : Second S i A B) (hx : S.Extra i A x) :
    ∃ j, j≠i ∧ duo i 2 j (B j)=x := by
  have chosen := (Count.except i).map (fun j => duo i 2 j (B j))
    (fun _ ji _ _ e => duoIdx ji e (cost _ ji).1)
  have cnt := C.extras
  have := i.isLt
  rw [show 3*d-(3+2*(d-1))=d-1 by omega] at cnt
  apply chosen.saturate cnt _ x hx
  rintro _ ⟨j,ji,rfl⟩
  exact (cost _ ji).2.2.2

theorem onePlane (cost : Second S i A B) (ji : j≠i) (bp : 0<b)
    (h : S.Extra i A (duo i a j b)) : a=2 ∧ b=B j := by
  obtain ⟨k,ki,eq⟩ := C.extraForm cost h
  have ej := congrFun eq j
  have ei := congrFun eq i
  by_cases jk : j=k
  · subst k
    simp [ji] at ej
    simp [Ne.symm ji] at ei
    exact ⟨ei.symm,ej.symm⟩
  · simp [ji,jk] at ej
    omega

theorem costTwo (cost : Second S i A B) (ji : j≠i) (h : S.has (duo i 2 j v)) : B j≤v := by
  by_contra l
  obtain ⟨_,le,low,_⟩ := cost j ji
  obtain ⟨c,hc,lc,ec⟩ := C.needTwo ji h (by omega)
  have := C.onePlane cost ji hc ec
  omega

theorem reduced (cost : Second S i A B) (ji : j≠i) : T.m=3 := by
  obtain ⟨bp,bl,low,e⟩ := cost j ji
  have hm := C.sizes.2.1
  by_contra ne
  have le : S.cap j ≤ A j ∨ S.cap j ≤ B j := by
    have := C.twoLE
    rcases T.lastTwo C.ct with h|h
    · exact .inl (C.forceCap ji (C.cost.has ji) h (by omega))
    · exact .inr (C.forceCap ji e.1.1 h (by omega))
  obtain ⟨r,c,s,w,er,ev,hg,case⟩ := C.smallSplit ji (S.atCap ji 3) (by decide) (by omega)
  have ap := C.cost.pos ji
  rcases case with ⟨r1,c1⟩|⟨r2,cp,ee⟩
  · rw [show s=2 by omega] at hg
    have := C.costTwo cost ji hg
    omega
  · have := C.onePlane cost ji cp ee
    rw [show s=1 by omega] at hg
    have := C.cost.least ji hg
    omega

/-- Below both mixed costs in every direction, membership implies axis membership. -/
theorem lowMember (cost : Second S i A B) (hx : S.has x)
    (small : ∀ j, j≠i → x j<A j ∧ x j<B j) : T.has (x i) := by
  generalize eq : x i = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases z : n=0
    · rw [z];exact T.zero
    obtain ⟨w,y,hw,wp,hy,ew⟩ := S.posAtom (i:=i) hx (by omega)
    have ei := congrFun ew i
    rw [va] at ei
    by_cases base : S.Base i A w
    · rcases base with (h|⟨k,ki,e⟩)|⟨j,ji,e⟩
      · have tw := C.ax.get (a:=w i) (by rw [←asRay h.2];exact hw.1)
        have ty := ih (y i) (by omega) hy (by
          intro j ji
          have := small j ji
          have he := congrFun ew j
          rw [va] at he
          omega) rfl
        rw [←eq,←ei];exact T.add tw ty
      · rw [←e,rayOther (Ne.symm ki)] at wp;omega
      · have ej := congrFun ew j
        rw [va,←e,duoR ji] at ej
        have := small j ji
        omega
    · obtain ⟨j,ji,e⟩ := C.extraForm cost ⟨hw,base⟩
      have ej := congrFun ew j
      rw [va,←e,duoR ji] at ej
      have := small j ji
      omega

end BC.FG.One

-- Residues.lean

/-! At the nonsymmetric boundary, a gap in the residue class of F is
dominated by f in the semigroup order. A gap in the other nonzero class
is below both costs in every direction. -/
namespace BC
variable {d : Nat} {i j : Fin d} {S : FG d} {T : NS} {A B : Fin d → Nat}
    {x y : V d} {a b r : Nat}

theorem wholePlane (hd : d=2) (ji : j≠i) (x : V d) : onPlane x i j := by
  intro k ki kj
  omega

namespace FG.One
variable (C : S.One i T A 3 (3*d))
include C

theorem finalClass (px : S.PF x) (r : x i%T.m=T.F%T.m) : x=S.f := by
  have xi := T.top (C.ax.project C.hi px.1)
  obtain ⟨k,hk⟩ := residue_diff T.mpos xi r
  apply S.reflect px
  apply C.axisFill
  rw [vs,C.fi,hk,Nat.add_sub_cancel_left]
  exact T.mult T.hm k

theorem cheaper (cost : Second S i A B) (hm : T.m=3) (px : S.PF x)
    (ne : x≠S.f) (ji : j≠i) : x j<A j ∧ x j<B j := by
  have different : x i%T.m ≠ T.F%T.m := fun e => ne (C.finalClass px e)
  have xp := T.resPos (C.ax.project C.hi px.1)
  have fp := T.resPos T.gap
  have xr := Nat.mod_lt (x i) T.mpos
  have fr := Nat.mod_lt T.F T.mpos
  have top := S.top px.1 j
  have budget : ∀ r v, (r=1 ∨ r=2) → S.has (duo i r j v) → x j<v := by
    intro r v rs h
    by_cases rel : x i%T.m=r
    · exact C.resGap ji px.1 (by rw [rel];exact h)
    have alt : T.F%T.m=r := by omega
    have := C.resGap ji S.gap (b:=v) (by rw [C.fi,alt];exact h)
    omega
  exact ⟨budget 1 _ (.inl rfl) (C.cost.has ji),budget 2 _ (.inr rfl) (cost j ji).2.2.2.1.1⟩

theorem later (cost : Second S i A B) (hm : T.m=3) (px : S.PF x)
    (ne : x≠S.f) {v : Nat} (ord : x i<v) (res : x i%3=v%3) : T.has v := by
  obtain ⟨k,hk⟩ := residue_diff (by decide : 0<3) (Nat.le_of_lt ord) res
  have step := C.ax.put (T.mult (show T.has 3 by rw [←hm];exact T.hm) k)
  have h := px.2 _ step (rayPos i (by omega))
  have := C.lowMember cost h (by
    intro j ji
    simpa [ji] using C.cheaper cost hm px ne ji)
  rwa [va,raySame,←hk] at this

/-- Every nonfinal pseudo-Frobenius element is at all of its transverse ceilings. -/
theorem topCost (cost : Second S i A B) (hm : T.m=3) (px : S.PF x)
    (ne : x≠S.f) (ji : j≠i) : x j+1=A j ∨ x j+1=B j := by
  have small := C.cheaper cost hm px ne ji
  by_contra no
  have h := px.2 _ (C.hi j ji) (rayPos j (by decide))
  have := C.lowMember cost h (by
    intro k ki
    by_cases kj : k=j
    · simp [kj];omega
    · simpa [kj] using C.cheaper cost hm px ne ki)
  rw [va,rayOther (Ne.symm ji),Nat.add_zero] at this
  exact C.ax.project C.hi px.1 this

theorem nonfinalUnique (cost : Second S i A B) (hm : T.m=3)
    (px : S.PF x) (py : S.PF y) (nx : x≠S.f) (ny : y≠S.f) : x=y := by
  have gx := C.ax.project C.hi px.1
  have gy := C.ax.project C.hi py.1
  have r : x i%3=y i%3 := by
    have rx : x i%T.m ≠ T.F%T.m := fun e => nx (C.finalClass px e)
    have ry : y i%T.m ≠ T.F%T.m := fun e => ny (C.finalClass py e)
    have xp := T.resPos gx
    have yp := T.resPos gy
    have fp := T.resPos T.gap
    rw [hm] at rx ry xp yp fp
    omega
  funext j
  by_cases ji : j=i
  · subst j
    rcases Nat.lt_trichotomy (x i) (y i) with l|e|g
    · exact False.elim (gy (C.later cost hm px nx l r))
    · exact e
    · exact False.elim (gx (C.later cost hm py ny g r.symm))
  have := C.cheaper cost hm px nx ji
  have := C.cheaper cost hm py ny ji
  have := C.topCost cost hm px nx ji
  have := C.topCost cost hm py ny ji
  omega

theorem atBoundary (hd : 2≤d) (ns : ¬ S.Sym) : Count S.PF 2 := by
  obtain ⟨B,cost⟩ := C.secondExists ns
  obtain ⟨j,ji⟩ := (Count.except i).exists_of_pos (by omega)
  have hm := C.reduced cost ji
  unfold Sym at ns
  obtain ⟨x,hx⟩ := Classical.not_forall.mp ns
  obtain ⟨px,nx⟩ := Classical.not_imp.mp hx
  apply ((Count.singleton S.f).addOne x nx).congr
  intro y
  constructor
  · rintro (rfl|rfl)
    · exact S.pfF
    · exact px
  intro py
  by_cases ny : y=S.f
  · exact .inl ny
  · exact .inr (C.nonfinalUnique cost hm py px ny nx)

end FG.One
end BC

-- Internal.lean

namespace BC.FG

variable {d : Nat} {S : FG d} {T : NS} {i : Fin d} {x : V d} {a : Nat}

/-- A structural alternative retaining the exceptional case for use in classification. -/
theorem lowCases {E : Nat} (ed : Count S.Atom E) (lim : E≤3*d) :
    ((E=2*d ∨ 3*d-1≤E) ∧ S.Sym) ∨
    (E=3*d ∧ ¬ S.Sym ∧ ∃ i T A, S.One i T A 3 (3*d)) := by
  obtain ⟨i,mi⟩ := S.missingExists
  by_cases other : ∀ k, k≠i → S.has (ray k 1)
  · obtain ⟨T,t⟩ := S.getAxis mi
    obtain ⟨p,ct⟩ := t.count ed
    obtain ⟨A,c⟩ := S.costExists mi
    have C : S.One i T A p E := ⟨ed,other,t,c,ct⟩
    by_cases p2 : p=2
    · exact .inl (C.twoAxis p2)
    have s := C.sizes
    have p3 : 3≤p := by omega
    by_cases sym : S.Sym
    · exact .inl ⟨.inr (C.lower p3),sym⟩
    obtain ⟨he,hp⟩ := C.noRegularCount sym p3 lim
    subst E p
    exact .inr ⟨rfl,sym,i,T,A,C⟩
  · obtain ⟨j,ne⟩ := Classical.not_forall.mp other
    obtain ⟨ji,mj⟩ := Classical.not_imp.mp ne
    obtain ⟨eq,s⟩ := twoMissing ed lim (Ne.symm ji) mi mj
    exact .inl ⟨.inr (by omega),s⟩

/-- The threshold theorem, including the gap in the possible embedding dimensions. -/
theorem threshold {E : Nat} (hd : 2≤d) (ed : Count S.Atom E) (lim : E≤3*d) :
    (E=2*d ∨ E=3*d-1 ∨ E=3*d) ∧
    ∃ t, Count S.PF t ∧ (t=1 ∨ (t=2 ∧ E=3*d)) := by
  rcases lowCases ed lim with ⟨eq,s⟩ | ⟨eq,ns,i,T,A,C⟩
  · exact ⟨by omega,1,S.symCount s,.inl rfl⟩
  · exact ⟨by omega,2,C.atBoundary hd ns,.inr ⟨rfl,eq⟩⟩

theorem higher (hd : 2≤d) (ed : Count S.Atom (2*d+2)) :
    d≤3 ∧ ∃ n, Count S.PF n ∧ n≤2 ∧ (d=3 → n=1) := by
  obtain ⟨dim,t,c,e⟩ := threshold hd ed (by omega)
  exact ⟨by omega,t,c,by omega,by omega⟩

theorem soleRay (hd : d=1) (i : Fin d) (x : V d) : x=ray i (x i) :=
  asRay (by intro j ne;omega)

theorem linePF (hd : d=1) (t : S.On i T) : S.PF (ray i a) ↔ T.PF a := by
  constructor
  · intro h
    refine ⟨fun r => h.1 (t.put r),?_⟩
    intro b hb pos
    apply t.get
    rw [rayAdd]
    exact h.2 _ (t.put hb) (rayPos i pos)
  · intro h
    refine ⟨fun r => h.1 (t.get r),?_⟩
    intro y hy ne
    have e := soleRay hd i y
    have hp : 0 < y i := Nat.pos_of_ne_zero (by intro z;rw [z,rayZero] at e;exact ne e)
    rw [e,←rayAdd]
    exact t.put (h.2 _ (t.get (by rw [←e];exact hy)) hp)

theorem dimensionOne (hd : d=1) (ed : Count S.Atom (2*d+2)) (am : S.Almost) :
    ∃ n, Count S.PF n ∧ n≤3 := by
  obtain ⟨i,mi⟩ := S.missingExists
  obtain ⟨T,t⟩ := S.getAxis mi
  obtain ⟨k,ck⟩ := t.count ed
  have h := (t.pureCount ck).congr (Q:=S.Atom)
    (fun _ => ⟨fun h => h.1,fun a => ⟨a,by intro j ne;omega⟩⟩)
  have hk := h.unique ed
  have ef := t.F_eq (by intro j ne;omega)
  have amt : T.Almost := by
    intro p hp ne
    have n : ray i p≠S.f := by
      intro e
      have := congrFun e i
      simp [ef] at this
      exact ne this
    have hh := am _ ((linePF hd t).mpr hp) n
    have ee : S.f-ray i p = ray i (T.F-p) := by
      calc
        _ = ray i ((S.f-ray i p) i) := soleRay hd i _
        _ = _ := by simp [ef]
    rw [ee] at hh
    exact (linePF hd t).mp hh
  obtain ⟨n,cn⟩ := T.pfcount
  refine ⟨n,?_,T.fourBound (by rw [show 4=k by omega];exact ck) amt cn⟩
  apply (cn.map (ray i) (fun _ _ _ _ e => rayInj e)).congr
  intro x
  constructor
  · rintro ⟨a,ha,rfl⟩;exact (linePF hd t).mpr ha
  · intro hx
    exact ⟨x i,(linePF hd t).mp (by rw [←soleRay hd i x];exact hx),(soleRay hd i x).symm⟩

theorem bound (hd : 0<d) (ed : Count S.Atom (2*d+2)) (am : S.Almost) :
    ∃ n, Count S.PF n ∧ n≤3 := by
  by_cases h1 : d=1
  · exact dimensionOne h1 ed am
  · obtain ⟨_,n,cn,hn,_⟩ := higher (by omega : 2≤d) ed
    exact ⟨n,cn,by omega⟩

end BC.FG

-- Conjecture.lean

/-!
Bhardwaj and Cisto, arXiv:2505.11091v1, Conjecture 3.5.

The public statement uses the coordinatewise maximal gaps exactly as in
Section 1 of the paper. V d is Fin d → Nat. All vector operations are
pointwise. Count P n means a duplicate-free enumeration of all and only
the objects satisfying P, of length n (Counting.lean).
-/
namespace BC

variable {d : Nat} {x y : V d}

/-- An additive submonoid with finite complement. -/
structure GNS (d : Nat) where
  mem : V d → Prop
  zero : mem 0
  add : ∀ {x y}, mem x → mem y → mem (x+y)
  finiteGaps : ∃ L : List (V d), ∀ x, x ∈ L ↔ ¬mem x

namespace GNS
variable (S : GNS d)

/-- The indecomposable nonzero elements. -/
def atom (a : V d) : Prop :=
  S.mem a ∧ a ≠ 0 ∧ ∀ y z, S.mem y → S.mem z → y+z=a → y=0 ∨ z=0

def pf (p : V d) : Prop :=
  ¬S.mem p ∧ ∀ y, S.mem y → y ≠ 0 → S.mem (p+y)

/-- Coordinatewise maximality, without any assumption of a maximum. -/
def maximalGap (p : V d) : Prop :=
  ¬S.mem p ∧ ∀ y, ¬S.mem y → (∀ i, p i ≤ y i) → y=p

def frobenius (f : V d) : Prop :=
  S.maximalGap f ∧ ∀ g, S.maximalGap g → g=f

def almostSymmetric : Prop :=
  ∃ f, S.frobenius f ∧ ∀ p, S.pf p → p≠f → S.pf (f-p)

def embeddingDimension (e : Nat) : Prop := Count S.atom e
def typeIs (t : Nat) : Prop := Count S.pf t

theorem dominates (f : V d) (h : S.frobenius f) (hx : ¬S.mem x) (i : Fin d) :
    x i ≤ f i := by
  obtain ⟨L,e⟩ := S.finiteGaps
  have bd : ∀ y, y ∈ L → total y ≤ (L.map total).sum := by
    clear e
    induction L with
    | nil => simp
    | cons a K ih =>
      intro y hy
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      · have := ih y hy;omega
  let Q := fun n => ∃ y, ¬S.mem y ∧ (∀ k, x k≤y k) ∧ total y=n
  have initial : ∃ n, Q n := ⟨total x,x,hx,fun _ => Nat.le_refl _,rfl⟩
  obtain ⟨n,⟨y,hy,le,ey⟩,high⟩ := greatestNat initial (L.map total).sum (by
    rintro _ ⟨w,hw,_,rfl⟩
    exact bd _ ((e _).mpr hw))
  have m : S.maximalGap y := by
    refine ⟨hy,?_⟩
    intro z hz yz
    have hn := high (total z) ⟨z,hz,fun k => Nat.le_trans (le k) (yz k),rfl⟩
    have eq : y+(z-y)=z := by funext k;exact Nat.add_sub_of_le (yz k)
    by_cases zy : z-y=0
    · rw [zy,add0] at eq; exact eq.symm
    have pos := totalPos zy
    have et := congrArg total eq
    rw [totalAdd] at et
    omega
  rw [←h.2 y m]
  exact le i

def asFG (f : V d) (h : S.frobenius f) : FG d :=
  ⟨S.mem,S.zero,S.add,f,h.1.1,fun {_} hx => S.dominates f h hx⟩

/-- Up to embedding dimension 3d there is a gap in the possible dimensions,
and only the upper endpoint can have more than one pseudo-Frobenius element. -/
theorem threshold {E : Nat} (hd : 2≤d) (ed : S.embeddingDimension E) (lim : E≤3*d)
    (h : ∃ f, S.frobenius f) :
    (E=2*d ∨ E=3*d-1 ∨ E=3*d) ∧
    ∃ t, S.typeIs t ∧ (t=1 ∨ (t=2 ∧ E=3*d)) := by
  obtain ⟨f,hf⟩ := h
  exact FG.threshold (S:=S.asFG f hf) hd ed lim

/-- The stronger higher-dimensional statement does not require almost symmetry. -/
theorem frobenius_bound (hd : 2≤d) (ed : S.embeddingDimension (2*d+2))
    (h : ∃ f, S.frobenius f) :
    d≤3 ∧ ∃ t, S.typeIs t ∧ t≤2 ∧ (d=3 → t=1) := by
  obtain ⟨f,hf⟩ := h
  exact FG.higher (S:=S.asFG f hf) hd ed

/-- Conjecture 3.5, including existence of the asserted cardinality. -/
theorem conjecture_3_5 (hd : 0<d) (ed : S.embeddingDimension (2*d+2))
    (h : S.almostSymmetric) : ∃ t, S.typeIs t ∧ t≤3 := by
  obtain ⟨f,hf,c⟩ := h
  exact FG.bound (S:=S.asFG f hf) hd ed c

theorem type_le_three (hd : 0<d) (ed : S.embeddingDimension (2*d+2))
    (h : S.almostSymmetric) {t : Nat} (ht : S.typeIs t) : t≤3 := by
  obtain ⟨u,hu,le⟩ := S.conjecture_3_5 hd ed h
  rw [Count.unique ht hu]
  exact le

end GNS
end BC

#print axioms BC.GNS.conjecture_3_5
#print axioms BC.GNS.type_le_three
#print axioms BC.GNS.frobenius_bound
#print axioms BC.GNS.threshold

-- Generators.lean

/-! Verification of the identification between atoms and a minimal generating
set, and the bound with an explicit minimal generating set as input. -/
namespace BC
variable {d : Nat}

/-- Finite sums from G, with the empty sum allowed. -/
inductive Span (G : V d → Prop) : V d → Prop where
  | zero : Span G 0
  | step {a x : V d} : G a → Span G x → Span G (a+x)

theorem Span.single {G : V d → Prop} {x : V d} (h : G x) : Span G x := by
  simpa using (Span.step h Span.zero)

theorem Span.add {G : V d → Prop} {x y : V d} (hx : Span G x) (hy : Span G y) :
    Span G (x+y) := by
  induction hx with
  | zero => simpa using hy
  | step ha _ ih => rw [vassoc];exact .step ha ih

namespace GNS
variable (S : GNS d) {G : V d → Prop} {x : V d}

def generates (G : V d → Prop) : Prop := ∀ x, Span G x ↔ S.mem x

def minimalGenerators (G : V d → Prop) : Prop :=
  S.generates G ∧ ∀ H : V d → Prop, (∀ a, H a → G a) → S.generates H → ∀ a, G a → H a

theorem atomsGenerate : S.generates S.atom := by
  intro x
  constructor
  · intro h
    induction h with
    | zero => exact S.zero
    | step ha _ ih => exact S.add ha.1 ih
  · intro hx
    generalize e : total x = n
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      by_cases z : x=0
      · rw [z];exact .zero
      by_cases a : S.atom x
      · exact .single a
      have bad : ¬∀ y w, S.mem y → S.mem w → y+w=x → y=0 ∨ w=0 :=
        fun h => a ⟨hx,z,h⟩
      obtain ⟨y,bad⟩ := Classical.not_forall.mp bad
      obtain ⟨w,bad⟩ := Classical.not_forall.mp bad
      obtain ⟨hy,bad⟩ := Classical.not_imp.mp bad
      obtain ⟨hw,bad⟩ := Classical.not_imp.mp bad
      obtain ⟨he,ne⟩ := Classical.not_imp.mp bad
      have yp := totalPos (show y≠0 from fun v => ne (.inl v))
      have wp := totalPos (show w≠0 from fun v => ne (.inr v))
      rw [←he,totalAdd] at e
      rw [←he]
      exact Span.add (ih (total y) (by omega) y hy rfl) (ih (total w) (by omega) w hw rfl)

theorem necessary (h : S.generates G) (a : S.atom x) : G x := by
  have hs := (h x).mpr a.1
  induction hs with
  | zero => exact False.elim (a.2.1 rfl)
  | @step b y hb hy ih =>
    have bm := (h b).mp (.single hb)
    rcases a.2.2 b y bm ((h y).mp hy) rfl with z|z
    · subst b;rw [zeroAdd] at a ⊢;exact ih a
    · subst y;simpa using hb

theorem atomsMinimal : S.minimalGenerators S.atom :=
  ⟨S.atomsGenerate,fun _ _ h _ a => S.necessary h a⟩

theorem minimalIff : S.minimalGenerators G ↔ ∀ x, G x ↔ S.atom x := by
  constructor
  · intro h x
    exact ⟨h.2 S.atom (fun _ a => S.necessary h.1 a) S.atomsGenerate x,
      fun a => S.necessary h.1 a⟩
  · intro e
    have eq : G=S.atom := funext (fun x => propext (e x))
    rw [eq];exact S.atomsMinimal

theorem bound_from_generators (hd : 0<d) (h : S.almostSymmetric)
    (mg : S.minimalGenerators G) (cg : Count G (2*d+2)) :
    ∃ t, Count S.pf t ∧ t≤3 := S.conjecture_3_5 hd (cg.congr (S.minimalIff.mp mg)) h

end GNS
end BC

#print axioms BC.GNS.bound_from_generators

-- RawCheck.lean

/-!
Independent check of the public theorem on an arbitrary predicate on
functions Fin d → Nat. The pairing hypothesis uses addition, so no convention
on truncated natural subtraction occurs in the statement.
-/
namespace IndependentAudit
open BC

def memberPF {d : Nat} (S : (Fin d → Nat) → Prop) (x : Fin d → Nat) :=
  ¬S x ∧ ∀ y : Fin d → Nat, S y → y ≠ (fun _ => 0) → S (fun i => x i + y i)
def maxGap {d : Nat} (S : (Fin d → Nat) → Prop) (x : Fin d → Nat) :=
  ¬S x ∧ ∀ y : Fin d → Nat, ¬S y → (∀ i, x i ≤ y i) → y=x

theorem independentlyRestated {d : Nat} (hd : 0<d) (S : (Fin d → Nat) → Prop)
    (zero : S (fun _ => 0)) (add : ∀ {x y : Fin d → Nat}, S x → S y → S (fun i => x i + y i))
    (finite : ∃ l : List (Fin d → Nat), ∀ x, x ∈ l ↔ ¬S x)
    (edim : ∃ l : List (Fin d → Nat), l.Nodup ∧ l.length = 2*d+2 ∧
      ∀ x, x ∈ l ↔ S x ∧ x ≠ (fun _ => 0) ∧
        ∀ y z : Fin d → Nat, S y → S z → (fun i => y i + z i) = x →
          y = (fun _ => 0) ∨ z = (fun _ => 0))
    (f : Fin d → Nat)
    (max : maxGap S f) (uniq : ∀ g, maxGap S g → g=f)
    (almost : ∀ p, memberPF S p → p≠f → ∃ q, memberPF S q ∧ ∀ i, p i + q i = f i) :
    ∃ l : List (Fin d → Nat), l.Nodup ∧ l.length ≤ 3 ∧ ∀ x, x ∈ l ↔ memberPF S x := by
  let T : GNS d := ⟨S,zero,add,finite⟩
  have ha : T.almostSymmetric := by
    refine ⟨f,⟨max,uniq⟩,?_⟩
    intro p hp ne
    obtain ⟨q,hq,he⟩ := almost p hp ne
    have e : f-p=q := by
      funext i
      change f i - p i = q i
      rw [← he i]
      omega
    rw [e]
    exact hq
  obtain ⟨t,⟨l,nd,le,iff⟩,bound⟩ := T.conjecture_3_5 hd edim ha
  exact ⟨l,nd,by omega,iff⟩

theorem higherRestated {d : Nat} (hd : 2≤d) (S : (Fin d → Nat) → Prop)
    (zero : S (fun _ => 0)) (add : ∀ {x y : Fin d → Nat}, S x → S y → S (fun i => x i + y i))
    (finite : ∃ l : List (Fin d → Nat), ∀ x, x ∈ l ↔ ¬S x)
    (edim : ∃ l : List (Fin d → Nat), l.Nodup ∧ l.length = 2*d+2 ∧
      ∀ x, x ∈ l ↔ S x ∧ x ≠ (fun _ => 0) ∧
        ∀ y z : Fin d → Nat, S y → S z → (fun i => y i + z i) = x →
          y = (fun _ => 0) ∨ z = (fun _ => 0))
    (f : Fin d → Nat)
    (max : maxGap S f) (uniq : ∀ g, maxGap S g → g=f) :
    d ≤ 3 ∧ ∃ l : List (Fin d → Nat), l.Nodup ∧ l.length ≤ 2 ∧
      (d = 3 → l.length = 1) ∧ ∀ x, x ∈ l ↔ memberPF S x := by
  let T : GNS d := ⟨S,zero,add,finite⟩
  obtain ⟨limit,t,⟨l,nd,le,iff⟩,bound,exactThree⟩ :=
    T.frobenius_bound hd edim ⟨f,max,uniq⟩
  exact ⟨limit,l,nd,by omega,by omega,iff⟩

end IndependentAudit

#print axioms IndependentAudit.independentlyRestated
#print axioms IndependentAudit.higherRestated

-- Shape.lean

/-! The almost symmetric semigroups at the 3d boundary of type two. A shape records
the coordinate orientation together with the parameters u and c. -/
namespace BC

structure Shape (d : Nat) where
  hd : 2≤d
  i : Fin d
  j : Fin d
  ne : j≠i
  u : Nat
  c : Nat
  up : 0<u
  cp : 0<c
  nz : u%3≠0
  rule : c=1 ∨ u=1 ∨ u=2

namespace Shape
variable {d : Nat} (D : Shape d) {x y z : V d} {a b r s : Nat}

def inside (x : V d) : Prop :=
  (x D.i%3 = D.u%3 ∧ x D.i ≤ D.u ∧ x D.j < D.c) ∨
  (x D.i%3 = (2*D.u)%3 ∧ x D.i ≤ 2*D.u ∧ x D.j < 2*D.c-1)

def hole (x : V d) : Prop := onPlane x D.i D.j ∧ D.inside x

def pt (a b : Nat) := duo D.i a D.j b
def middle := D.pt D.u (D.c-1)
def last := D.pt (2*D.u) (2*D.c-2)

theorem eqPt (h : onPlane x D.i D.j) : x=D.pt (x D.i) (x D.j) :=
  asDuo (Ne.symm D.ne) h
@[simp] theorem left (a b : Nat) : D.pt a b D.i = a := duoL (Ne.symm D.ne) a b
@[simp] theorem right (a b : Nat) : D.pt a b D.j = b := duoR D.ne a b
@[simp] theorem pt0 : D.pt 0 0=0 := by simp [pt,duo]
theorem ptAdd (a b r s : Nat) : D.pt (a+r) (b+s)=D.pt a b+D.pt r s :=
  duoAdd D.i a r D.j b s
theorem atPt (a b : Nat) : onPlane (D.pt a b) D.i D.j := FG.duoplane _ _ _ _
theorem ext (px : onPlane x D.i D.j) (py : onPlane y D.i D.j) (hi : x D.i=y D.i) (hj : x D.j=y D.j) : x=y :=
  (D.eqPt px).trans ((congr (congrArg D.pt hi) hj).trans (D.eqPt py).symm)

theorem ptInj (e : D.pt a b = D.pt r s) : a=r ∧ b=s :=
  ⟨by simpa using congrFun e D.i,by simpa using congrFun e D.j⟩

theorem toZero (px : onPlane x D.i D.j) (hi : x D.i=0) (hj : x D.j=0) : x=0 := by
  rw [D.eqPt px,hi,hj,pt0]

theorem hz : ¬D.hole 0 := by
  have := D.nz
  intro h
  have := h.2
  simp [inside] at this;omega

theorem closed (hx : ¬D.hole x) (hy : ¬D.hole y) : ¬D.hole (x+y) := by
  have nz := D.nz
  have cp := D.cp
  have up := D.up
  rintro ⟨plane,hit⟩
  obtain ⟨px,py⟩ := partsPlane (D.eqPt plane)
  have ax : ¬D.inside x := fun h => hx ⟨px,h⟩
  have ay : ¬D.inside y := fun h => hy ⟨py,h⟩
  simp only [inside,va] at ax ay
  apply (show ¬D.inside (x+y) from ?_) (by exact hit)
  clear hit
  simp only [inside,va]
  rw [Nat.add_mod]
  have cases3 (a : Nat) : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  have ur : (D.u%3=1 ∧ (2*D.u)%3=2) ∨ (D.u%3=2 ∧ (2*D.u)%3=1) := by omega
  rcases D.rule with e|e|e
  · rcases ur with z|z <;> rcases cases3 (x D.i) with fx|fx|fx <;>
      rcases cases3 (y D.i) with fy|fy|fy <;> omega
  · omega
  · omega

theorem finite : ∃ L : List (V d), ∀ x, x ∈ L ↔ D.hole x := by
  have hc := (Count.range (2*D.u+1)).prod (Count.range (2*D.c))
  have h := hc.map (fun w => D.pt w.1 w.2) (by
    intro x _ y _ e
    have h := D.ptInj e
    exact Prod.ext h.1 h.2)
  obtain ⟨_,L,_,_,e⟩ := h.finite_sub (Q:=D.hole) (by
    intro x hx
    obtain ⟨px,h⟩ := hx
    unfold inside at h
    refine ⟨(x D.i,x D.j),?_,(D.eqPt px).symm⟩
    dsimp
    omega)
  exact ⟨L,e⟩

def semigroup : GNS d :=
  ⟨fun x => ¬D.hole x,D.hz,fun {_ _} => D.closed,by
    obtain ⟨L,h⟩ := D.finite
    exact ⟨L,fun x => (h x).trans (Classical.not_not.symm)⟩⟩

theorem gaps : ¬D.semigroup.mem x ↔ D.hole x := Classical.not_not

theorem midGap : D.hole D.middle := by
  have := D.cp
  refine ⟨D.atPt _ _,.inl ?_⟩
  simp [middle];omega
theorem lastGap : D.hole D.last := by
  have := D.cp
  refine ⟨D.atPt _ _,.inr ?_⟩
  simp [last];omega
theorem top (h : D.hole x) (k : Fin d) : x k ≤ D.last k := by
  have := D.cp
  have := D.ne
  obtain ⟨px,v⟩ := h
  unfold inside at v
  by_cases ki : k=D.i
  · simp [ki,last];omega
  by_cases kj : k=D.j
  · simp [kj,last];omega
  rw [px _ ki kj];omega

theorem frob : D.semigroup.frobenius D.last := by
  have max : D.semigroup.maximalGap D.last := by
    refine ⟨D.gaps.mpr D.lastGap,?_⟩
    intro y hy le
    funext k
    exact Nat.le_antisymm (D.top (D.gaps.mp hy) k) (le k)
  exact ⟨max,fun y hy => (hy.2 _ max.1 (D.top (D.gaps.mp hy.1))).symm⟩

theorem sum : D.middle+D.middle = D.last := by
  have := D.cp
  unfold middle last
  rw [←ptAdd,show D.u+D.u=2*D.u by omega,show D.c-1+(D.c-1)=2*D.c-2 by omega]

theorem midPF : D.semigroup.pf D.middle := by
  refine ⟨D.gaps.mpr D.midGap,?_⟩
  intro y sy ne
  rintro ⟨plane,hit⟩
  have py := (partsPlane (D.eqPt plane)).2
  have hn : y D.i≠0 ∨ y D.j≠0 := by
    by_contra no
    apply ne
    exact D.toZero py (by omega) (by omega)
  have h : ¬D.inside y := fun w => sy ⟨py,w⟩
  have := D.nz
  have := D.cp
  simp only [inside,va,middle,left,right] at h hit
  omega

theorem lastPF : D.semigroup.pf D.last := by
  refine ⟨D.gaps.mpr D.lastGap,?_⟩
  intro y _ ne
  obtain ⟨k,pos⟩ := somePos ne
  by_contra h
  have := D.top (D.gaps.mp h) k
  rw [va] at this
  omega

theorem pf (z : V d) : D.semigroup.pf z ↔ z=D.middle ∨ z=D.last := by
  constructor
  · intro h
    have a := D.gaps.mp h.1
    have nz := D.nz
    have cp := D.cp
    have plus3 : ¬D.hole (z+D.pt 3 0) :=
      h.2 _ (show ¬D.hole (D.pt 3 0) by simp [hole,inside,atPt];omega)
        (nonzero (i:=D.i) (by simp))
    have plus1 : ¬D.hole (z+D.pt 0 1) :=
      h.2 _ (show ¬D.hole (D.pt 0 1) by simp [hole,inside,atPt];omega)
        (nonzero (i:=D.j) (by simp))
    have px := a.1
    have step (a b : Nat) : onPlane (z+D.pt a b) D.i D.j := by
      intro k ki kj
      rw [va,px _ ki kj,D.atPt _ _ _ ki kj,Nat.zero_add]
    have n3 : ¬ D.inside (z+D.pt 3 0) := fun e => plus3 ⟨step _ _,e⟩
    have n1 : ¬ D.inside (z+D.pt 0 1) := fun e => plus1 ⟨step _ _,e⟩
    simp only [inside,va,left,right] at n3 n1
    rcases a.2 with e|e
    · exact .inl (D.ext px (D.atPt _ _) (by simp [middle];omega) (by simp [middle];omega))
    · exact .inr (D.ext px (D.atPt _ _) (by simp [last];omega) (by simp [last];omega))
  · rintro (rfl|rfl)
    · exact D.midPF
    · exact D.lastPF

theorem typeTwo : D.semigroup.typeIs 2 := by
  have he : D.middle ≠ D.last := by
    intro e
    have := D.up
    have := congrFun e D.i
    simp [middle,last] at this
    omega
  exact ((Count.singleton D.middle).union (Count.singleton D.last)
    (by rintro _ rfl e;exact he e)).congr (fun x => (D.pf x).symm)

theorem almost : D.semigroup.almostSymmetric := by
  refine ⟨D.last,D.frob,?_⟩
  intro z hz ne
  have e := ((D.pf z).mp hz).resolve_right ne
  have eq : D.last-z=D.middle := by
    rw [e,←D.sum]
    funext k
    simp
  rw [eq];exact D.midPF

end Shape
end BC

-- ShapeGenerators.lean

namespace BC.Shape
variable {d : Nat} (D : Shape d) {x y z : V d} {a b r s : Nat}

def six (x : V d) : Prop :=
  x=D.pt 3 0 ∨ x=D.pt (D.u+3) 0 ∨ x=D.pt (2*D.u+3) 0 ∨ x=D.pt 0 1 ∨
  x=D.pt (D.u%3) D.c ∨ x=D.pt ((2*D.u)%3) (2*D.c-1)

theorem ptEq : D.pt a b=D.pt r s ↔ a=r ∧ b=s :=
  ⟨D.ptInj,by rintro ⟨rfl,rfl⟩;rfl⟩

theorem sixSize : Count D.six 6 := by
  refine ⟨[D.pt 3 0,D.pt (D.u+3) 0,D.pt (2*D.u+3) 0,D.pt 0 1,
    D.pt (D.u%3) D.c,D.pt ((2*D.u)%3) (2*D.c-1)],?_,rfl,?_⟩
  · have := D.up
    have := D.nz
    have := D.cp
    simp [List.nodup_cons,ptEq];omega
  · intro x; simp [six]

theorem genMem (h : D.six x) : D.semigroup.mem x := by
  change ¬D.hole x
  have := D.nz
  have := D.cp
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hole,atPt,inside] <;> omega

theorem spanAdd (h : Span D.six (D.pt a b)) (k l : Nat) :
    Span D.six (D.pt (a+3*k) (b+l)) := by
  have h3 : Span D.six (D.pt 3 0) := .single (.inl rfl)
  have h1 : Span D.six (D.pt 0 1) := .single (.inr (.inr (.inr (.inl rfl))))
  induction l with
  | zero =>
    induction k with
    | zero => simpa
    | succ k ih =>
      have e := ih.add h3
      rw [←ptAdd] at e
      simpa [Nat.mul_succ,Nat.add_assoc] using e
  | succ l ih =>
    have e := ih.add h1
    rw [←ptAdd] at e
    simpa [Nat.add_assoc] using e

theorem spanClass (px : onPlane x D.i D.j) (h : Span D.six (D.pt a b)) (la : a ≤ x D.i) (lb : b ≤ x D.j)
    (hr : a%3=x D.i%3) : Span D.six x := by
  obtain ⟨k,ek⟩ := residue_diff (by decide : 0<3) la hr
  obtain ⟨l,el⟩ := Nat.exists_eq_add_of_le lb
  have := D.spanAdd h k l
  rwa [D.eqPt px,ek,el]

theorem genPlane (px : onPlane x D.i D.j) (h : D.semigroup.mem x) : Span D.six x := by
    have hx : ¬D.inside x := fun w => h ⟨px,w⟩
    unfold inside at hx
    have nz := D.nz
    have up := D.up
    by_cases r0 : x D.i%3=0
    · exact D.spanClass px (a:=0) (b:=0) (by rw [pt0]; exact .zero) (by omega) (by omega) (by omega)
    by_cases r1 : x D.i%3=D.u%3
    · by_cases small : x D.i≤D.u
      · exact D.spanClass px (a:=D.u%3) (b:=D.c)
          (.single (.inr (.inr (.inr (.inr (.inl rfl)))))) (by omega) (by omega) (by omega)
      · exact D.spanClass px (a:=D.u+3) (b:=0)
          (.single (.inr (.inl rfl))) (by omega) (by omega) (by omega)
    have r2 : x D.i%3=(2*D.u)%3 := by omega
    by_cases small : x D.i ≤ 2*D.u
    · exact D.spanClass px (a:=(2*D.u)%3) (b:=2*D.c-1)
        (.single (.inr (.inr (.inr (.inr (.inr rfl)))))) (by omega) (by omega) (by omega)
    · exact D.spanClass px (a:=2*D.u+3) (b:=0)
        (.single (.inr (.inr (.inl rfl)))) (by omega) (by omega) (by omega)

/-- Any two positive axis summands are too large or have the wrong residue. -/
theorem axisSplit (px : onPlane x D.i D.j) (py : onPlane y D.i D.j)
    (hx : ¬D.inside x) (hy : ¬D.inside y)
    (ej : x D.j+y D.j=0) (ei : x D.i+y D.i=3 ∨ x D.i+y D.i=D.u+3 ∨
      x D.i+y D.i=2*D.u+3) : x=0 ∨ y=0 := by
  have nz := D.nz
  have cp := D.cp
  simp only [inside] at hx hy
  by_cases z : x D.i=0
  · exact .inl (D.toZero px z (by omega))
  by_cases z' : y D.i=0
  · exact .inr (D.toZero py z' (by omega))
  exfalso
  have spec (n : Nat) (h1 : n%3=D.u%3 → n>D.u) (h2 : n%3=(2*D.u)%3 → n>2*D.u) :
      n%3=0 ∨ (n%3=D.u%3 ∧ n≥D.u+3) ∨
      (n%3=(2*D.u)%3 ∧ n≥2*D.u+3) := by
    clear hx hy ei ej z z'
    by_cases ez : n%3=0
    · exact .inl ez
    by_cases eu : n%3=D.u%3
    · have := h1 eu
      exact .inr (.inl ⟨eu,by omega⟩)
    have ev : n%3=(2*D.u)%3 := by omega
    have := h2 ev
    exact .inr (.inr ⟨ev,by omega⟩)
  have ax := spec (x D.i) (by omega) (by omega)
  have ay := spec (y D.i) (by omega) (by omega)
  have su := Nat.add_mod (x D.i) (y D.i) 3
  have xm : 3≤x D.i := by omega
  have ym : 3≤y D.i := by omega
  have ex : x D.i%3=0 ∨ y D.i%3=0 := by omega
  rcases ex with e|e
  · rw [e,Nat.zero_add,Nat.mod_mod] at su
    rcases ei with eq|eq|eq <;> rw [eq] at su <;> omega
  · rw [e,Nat.add_zero,Nat.mod_mod] at su
    rcases ei with eq|eq|eq <;> rw [eq] at su <;> omega

theorem mixedSplit (px : onPlane x D.i D.j) (py : onPlane y D.i D.j)
    (hx : ¬D.inside x) (hy : ¬D.inside y)
    (ei : (x D.i+y D.i=0 ∧ x D.j+y D.j=1) ∨
      (x D.i+y D.i=D.u%3 ∧ x D.j+y D.j=D.c) ∨
      (x D.i+y D.i=(2*D.u)%3 ∧ x D.j+y D.j=2*D.c-1)) : x=0 ∨ y=0 := by
  have nz := D.nz
  have cp := D.cp
  simp only [inside] at hx hy
  by_cases z : x D.i=0 ∧ x D.j=0
  · exact .inl (D.toZero px z.1 z.2)
  by_cases z' : y D.i=0 ∧ y D.j=0
  · exact .inr (D.toZero py z'.1 z'.2)
  exfalso
  have h : x D.i ≤ 2 ∧ y D.i ≤ 2 := by omega
  have rx : x D.i%3=x D.i := by omega
  have ry : y D.i%3=y D.i := by omega
  have ur : (D.u%3=1 ∧ (2*D.u)%3=2) ∨ (D.u%3=2 ∧ (2*D.u)%3=1) := by omega
  rcases D.rule with e|e|e <;> rcases ur with w|w <;> omega

theorem atomOfGen (h : D.six z) : D.semigroup.atom z := by
  have up := D.up
  have nz := D.nz
  refine ⟨D.genMem h,?_,?_⟩
  · intro z0
    have h1 := congrFun z0 D.i
    have h2 := congrFun z0 D.j
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at h1 h2 <;> omega
  · intro x y hx hy e
    have pz : onPlane z D.i D.j := by
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact D.atPt _ _
    obtain ⟨px,py⟩ := partsPlane (e.trans (D.eqPt pz))
    have mx : ¬D.inside x := fun v => hx ⟨px,v⟩
    have my : ¬D.inside y := fun v => hy ⟨py,v⟩
    have ei := congrFun e D.i
    have ej := congrFun e D.j
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [va,left,right] at ei ej
    · exact D.axisSplit px py mx my ej (.inl ei)
    · exact D.axisSplit px py mx my ej (.inr (.inl ei))
    · exact D.axisSplit px py mx my ej (.inr (.inr ei))
    · exact D.mixedSplit px py mx my (.inl ⟨ei,ej⟩)
    · exact D.mixedSplit px py mx my (.inr (.inl ⟨ei,ej⟩))
    · exact D.mixedSplit px py mx my (.inr (.inr ⟨ei,ej⟩))

def outside (x : V d) : Prop :=
  ∃ k, k≠D.i ∧ k≠D.j ∧ ∃ r, r<3 ∧ duo D.i r k 1=x

def gens (x : V d) : Prop := D.six x ∨ D.outside x

theorem sixPlane (h : D.six x) : onPlane x D.i D.j := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact D.atPt _ _

theorem notPlane (h : D.outside x) : ¬onPlane x D.i D.j := by
  obtain ⟨k,ki,kj,r,_,rfl⟩ := h
  intro px
  have := px k ki kj
  simp [ki] at this

theorem size : Count D.gens (3*d) := by
  have idx := ((Count.except D.i).exclude D.j D.ne).prod (Count.range 3)
  have hs : Count D.outside ((d-1-1)*3) := by
    apply (idx.map (fun w => duo D.i w.2 w.1 1) (by
      rintro ⟨k,a⟩ ⟨⟨ki,_⟩,_⟩ ⟨l,b⟩ ⟨⟨li,_⟩,_⟩ h
      change duo D.i a k 1 = duo D.i b l 1 at h
      exact Prod.ext (duoIdx ki h (by decide)) (by
        simpa [Ne.symm ki,Ne.symm li] using congrFun h D.i))).congr
    intro x
    constructor
    · rintro ⟨⟨k,a⟩,⟨⟨ki,kj⟩,lt⟩,h⟩
      exact ⟨k,ki,kj,a,lt,h⟩
    · rintro ⟨k,ki,kj,a,lt,h⟩
      exact ⟨(k,a),⟨⟨ki,kj⟩,lt⟩,h⟩
  have := D.hd
  rw [show 3*d=6+(d-1-1)*3 by omega]
  exact D.sixSize.union hs (fun _ a b => D.notPlane b (D.sixPlane a))

theorem smallAxis (h : D.semigroup.mem x) (px : onRay x D.i) (small : x D.i<3) : x=0 := by
  have nz := D.nz
  have cp := D.cp
  have up := D.up
  have hj := px _ D.ne
  have mx : ¬D.inside x := fun w => h ⟨fun l li _ => px l li,w⟩
  unfold inside at mx
  rw [asRay px,show x D.i=0 by omega,rayZero]

theorem outsideAtom (h : D.outside z) : D.semigroup.atom z := by
  refine ⟨fun gap => D.notPlane h gap.1,?_,?_⟩
  · intro zero
    exact D.notPlane h (by rw [zero];intro k _ _;rfl)
  · obtain ⟨k,ki,_,r,lt,rfl⟩ := h
    intro x y hx hy e
    obtain ⟨px,py⟩ := partsPlane e
    have ei := congrFun e D.i
    have ek := congrFun e k
    simp [Ne.symm ki] at ei
    simp [ki] at ek
    by_cases z : x k=0
    · left
      apply D.smallAxis hx _ (by omega)
      intro l li
      by_cases lk : l=k
      · rwa [lk]
      · exact px l li lk
    · right
      apply D.smallAxis hy _ (by omega)
      intro l li
      by_cases lk : l=k
      · rw [lk];omega
      · exact py l li lk

theorem outsideOnly (h : D.semigroup.atom x) (no : ¬onPlane x D.i D.j) : D.outside x := by
  unfold onPlane at no
  obtain ⟨k,n⟩ := Classical.not_forall.mp no
  obtain ⟨ki,n⟩ := Classical.not_imp.mp n
  obtain ⟨kj,ne⟩ := Classical.not_imp.mp n
  let w := duo D.i (x D.i%3) k 1
  have hw : D.outside w := ⟨k,ki,kj,x D.i%3,by omega,rfl⟩
  have le : ∀ l, w l ≤ x l := by
    intro l
    by_cases li : l=D.i
    · simp [w,li,Ne.symm ki];omega
    by_cases lk : l=k
    · simp [w,lk,ki];omega
    · simp [w,li,lk]
  have m : D.semigroup.mem (x-w) := by
    intro gap
    have g := gap.2
    have := D.nz
    simp only [inside,vs,w,duoL (Ne.symm ki)] at g
    omega
  have eq : w+(x-w)=x := funext (fun l => Nat.add_sub_of_le (le l))
  have a := D.outsideAtom hw
  have z := (h.2.2 _ _ a.1 m eq).resolve_left a.2.1
  rw [z,add0] at eq
  rwa [←eq]

theorem minimal : D.semigroup.minimalGenerators D.gens := by
  apply D.semigroup.minimalIff.mpr
  intro x
  constructor
  · rintro (a|a)
    · exact D.atomOfGen a
    · exact D.outsideAtom a
  intro h
  by_cases px : onPlane x D.i D.j
  · left
    have inS : ∀ y, Span D.six y → D.semigroup.mem y := by
      intro y hy
      induction hy with
      | zero => exact D.semigroup.zero
      | step b _ ih => exact D.semigroup.add (D.genMem b) ih
    have hs := D.genPlane px h.1
    clear px
    induction hs with
    | zero => exact False.elim (h.2.1 rfl)
    | @step a y ha hy ih =>
      rcases h.2.2 _ _ (D.genMem ha) (inS _ hy) rfl with z|z
      · subst a;rw [zeroAdd] at h ⊢;exact ih h
      · subst y;simpa using ha
  · exact .inr (D.outsideOnly h px)

theorem genAll : D.semigroup.generates D.gens := D.minimal.1

theorem ed : D.semigroup.embeddingDimension (3*d) :=
  D.size.congr (D.semigroup.minimalIff.mp D.minimal)

end BC.Shape

-- ShapeNecessity.lean

namespace BC
namespace FG
variable {d : Nat} {i j : Fin d} {S : FG d} {T : NS} {A : Fin d → Nat}
    {x y p : V d} {b : Nat}

/-- In the type-two case the sum of the smaller point with itself is f. -/
theorem half (h : S.Almost) (t : Count S.PF 2) :
    ∃ p, S.PF p ∧ p≠S.f ∧ p+p=S.f := by
  obtain ⟨p,⟨hp,ne⟩,uniq⟩ := (t.exclude _ S.pfF).one
  have hm : S.PF (S.f-p) := h p hp ne
  have eq : p+(S.f-p)=S.f := by funext i;exact Nat.add_sub_of_le (S.top hp.1 i)
  have diff : S.f-p≠S.f := by
    intro bad
    rw [bad] at eq
    have z : p=0 := by
      funext i
      have := congrFun eq i
      simp at this
      exact this
    exact hp.1 (by rw [z];exact S.zero)
  rw [uniq _ ⟨hm,diff⟩] at eq
  exact ⟨p,hp,ne,eq⟩

namespace One
variable {B : Fin d → Nat} (C : S.One i T A 3 (3*d))
include C

theorem firstNonzero (hm : T.m=3) (hx : ¬S.has x) : x i%3≠0 := by
  have := T.resPos (C.ax.project C.hi hx)
  rw [hm] at this
  omega

theorem toGap (ji : j≠i) (hm : T.m=3) (hy : ¬S.has y)
    (le : x i≤y i) (le' : x j≤y j) (r : x i%3=y i%3) (px : onPlane x i j) :
    ¬S.has x := by
  intro hx
  obtain ⟨k,hk⟩ := residue_diff (by decide : 0<3) le r
  apply hy
  apply S.fillOne C.hi (S.add hx (C.ax.put (T.mult (show T.has 3 by rw [←hm];exact T.hm) k)))
  · simpa using hk.symm
  intro l li
  by_cases lj : l=j
  · simpa [lj,ji] using le'
  · simp [li,px l li lj]

theorem middleCost (cost : Second S i A B) (ji : j≠i) (hm : T.m=3) (hp : S.PF p)
    (ne : p≠S.f) (eq : p+p=S.f) :
    S.has (duo i (p i%3) j (p j+1)) := by
  have i2 := congrFun eq i
  have j2 := congrFun eq j
  rw [va] at i2 j2
  have u := C.firstNonzero hm hp.1
  have both := C.cheaper cost hm hp ne ji
  have le := C.topCost cost hm hp ne ji
  obtain ⟨bp,bl,_,e⟩ := cost j ji
  have al := C.minCap ji
  unfold cap at al bl
  by_cases r : p i%3=1
  · have fl : S.f j<B j := C.resGap ji S.gap (by
      rw [hm,show S.f i%3=2 by omega];exact e.1.1)
    rw [r,show p j+1=A j by omega];exact C.cost.has ji
  · have fl : S.f j<A j := C.resGap ji S.gap (by
      rw [hm,show S.f i%3=1 by omega];exact C.cost.has ji)
    rw [show p i%3=2 by omega,show p j+1=B j by omega];exact e.1.1

theorem parameterRule (cost : Second S i A B) (ji : j≠i) (hm : T.m=3) (hp : S.PF p)
    (ne : p≠S.f) (eq : p+p=S.f) : p j+1=1 ∨ p i=1 ∨ p i=2 := by
  have step := C.middleCost cost ji hm hp ne eq
  have u := C.firstNonzero hm hp.1
  have i2 := congrFun eq i
  have j2 := congrFun eq j
  rw [va,C.fi] at i2
  rw [va] at j2
  by_contra no
  have h := C.later cost hm hp ne (v:=T.F-p i%3) (by omega) (by omega)
  have := C.forceCap ji step h (by omega)
  unfold cap at this
  omega

theorem concentrated (cost : Second S i A B) (hd : 2≤d) (hm : T.m=3) (hp : S.PF p)
    (ne : p≠S.f) (eq : p+p=S.f) : ∃ j, j≠i ∧ onPlane S.f i j := by
  by_cases some : ∃ j, j≠i ∧ 0<p j
  · obtain ⟨j,ji,jp⟩ := some
    refine ⟨j,ji,?_⟩
    intro k ki kj
    have fk := congrFun eq k
    rw [va] at fk
    by_contra bad
    have use (l : Fin d) (li : l≠i) : S.has (duo i (p i) l (p l+1)) :=
      C.fit li (C.middleCost cost li hm hp ne eq) (T.mult T.hm (p i/T.m))
        (by rw [duoL (Ne.symm li),←hm];exact Nat.mod_add_div _ _) (by simp [li])
    apply S.gap
    apply S.fillOne C.hi (S.add (use j ji) (use k ki))
    · simpa [Ne.symm ji,Ne.symm ki] using congrFun eq i
    intro l li
    have el := congrFun eq l
    rw [va] at el
    by_cases lj : l=j
    · subst l;simp [ji,Ne.symm kj];omega
    by_cases lk : l=k
    · subst l;simp [ki,kj];omega
    · simp [li,lj,lk]
  obtain ⟨j,ji⟩ := (Count.except i).exists_of_pos (by omega)
  refine ⟨j,ji,?_⟩
  intro k ki _
  have := congrFun eq k
  rw [va] at this
  have h : ¬0<p k := fun pos => some ⟨k,ki,pos⟩
  omega

theorem exactShape (cost : Second S i A B) (hd : 2≤d) (hp : S.PF p)
    (ne : p≠S.f) (eq : p+p=S.f) :
    ∃ D : Shape d, ∀ x, ¬ S.has x ↔ D.hole x := by
  obtain ⟨l,li⟩ := (Count.except i).exists_of_pos (by omega)
  have hm := C.reduced cost li
  obtain ⟨j,ji,plane⟩ := C.concentrated cost hd hm hp ne eq
  have up := C.firstNonzero hm hp.1
  let D : Shape d := ⟨hd,i,j,ji,p i,p j+1,by omega,by omega,up,
    C.parameterRule cost ji hm hp ne eq⟩
  have step := C.middleCost cost ji hm hp ne eq
  have i2 := congrFun eq i
  have j2 := congrFun eq j
  rw [va] at i2 j2
  refine ⟨D,?_⟩
  intro x
  simp only [Shape.hole,Shape.inside,D]
  constructor
  · intro h
    have px : onPlane x i j := by
      intro k ki kj
      have := S.top h k
      have := plane k ki kj
      omega
    refine ⟨px,?_⟩
    have nr := C.firstNonzero hm h
    have xi := S.top h i
    have xj := S.top h j
    by_cases r : x i%3=p i%3
    · have bound : x i≤p i := by
        by_contra bad
        exact C.ax.project C.hi h (C.later cost hm hp ne (by omega) r.symm)
      have lt : x j < p j+1 := C.resGap ji h (by rw [hm,r];exact step)
      exact .inl ⟨r,bound,lt⟩
    · exact .inr ⟨by omega,by omega,by omega⟩
  · rintro ⟨px,⟨r,w,v⟩|⟨r,w,v⟩⟩
    · exact C.toGap ji hm hp.1 w (by omega) r px
    · exact C.toGap ji hm S.gap (by omega) (by omega) (by omega) px

end One
end FG
end BC

-- Classification.lean

/-! Exact characterization of almost symmetric examples of type two in d ≥ 2. -/
namespace BC
variable {d : Nat}

theorem GNS.eq_of_mem {S R : GNS d} (e : ∀ x, S.mem x ↔ R.mem x) : S=R := by
  have eq : S.mem=R.mem := funext (fun x => propext (e x))
  cases S
  cases R
  cases eq
  rfl

/-- Every possible orientation and all allowed parameter pairs are included. -/
theorem GNS.typeTwo_iff (S : GNS d) (hd : 2≤d) :
    (S.almostSymmetric ∧ S.embeddingDimension (3*d) ∧ S.typeIs 2) ↔
      ∃ D : Shape d, S.generates D.gens := by
  constructor
  · rintro ⟨⟨f,hf,am⟩,ed,t⟩
    let B := S.asFG f hf
    obtain ⟨p,hp,ne,eq⟩ := FG.half (S:=B) am t
    rcases FG.lowCases (S:=B) ed (Nat.le_refl _) with ⟨_,sym⟩|⟨_,ns,i,T,A,C⟩
    · exact False.elim (ne (sym _ hp))
    obtain ⟨cost,c⟩ := C.secondExists ns
    obtain ⟨D,hh⟩ := C.exactShape c hd hp ne eq
    refine ⟨D,?_⟩
    have eqs : S=D.semigroup := GNS.eq_of_mem (fun x => by
      change B.has x ↔ ¬D.hole x
      rw [←hh]
      exact Classical.not_not.symm)
    rw [eqs]
    exact D.genAll
  · rintro ⟨D,gen⟩
    have eqs : S=D.semigroup := GNS.eq_of_mem (fun x => (gen x).symm.trans (D.genAll x))
    rw [eqs]
    exact ⟨D.almost,D.ed,D.typeTwo⟩

end BC

#print axioms BC.GNS.typeTwo_iff
#print axioms BC.Shape.minimal
#print axioms BC.Shape.pf

-- Sharpness.lean

/-! Nonvacuity and sharpness in all possible dimensions. -/
namespace BC
namespace Sharpness

theorem frobOfTop {d : Nat} {S : GNS d} {f : V d} (hf : ¬S.mem f)
    (top : ∀ x, ¬S.mem x → ∀ i, x i ≤ f i) : S.frobenius f := by
  refine ⟨⟨hf,?_⟩,fun x hx => (hx.2 _ hf (top x hx.1)).symm⟩
  intro x hx le
  exact funext (fun i => Nat.le_antisymm (top x hx i) (le i))

theorem noSub {d : Nat} {S : GNS d} {x y : V d} (h : S.atom x) (hy : S.mem y)
    (ne : y≠0) (le : ∀ i, y i ≤ x i) (lt : ∃ i, y i < x i) : ¬S.mem (x-y) := by
  intro h'
  have eq : y+(x-y)=x := funext (fun i => Nat.add_sub_of_le (le i))
  have z := (h.2.2 _ _ hy h' eq).resolve_left ne
  obtain ⟨i,hi⟩ := lt
  have := congrFun z i
  rw [vs,vz] at this
  omega

namespace Line
variable {x y : V 1}

def pt (a : Nat) : V 1 := fun _ => a

theorem ext : x=y ↔ x 0=y 0 := by
  refine ⟨fun e => congrFun e _,fun h => ?_⟩
  funext i
  rw [show i=0 by omega];exact h

def line : GNS 1 where
  mem x := x 0 = 0 ∨ x 0 ≥ 4
  zero := .inl rfl
  add := by intro x y hx hy;rw [va];omega
  finiteGaps := by
    refine ⟨[pt 1,pt 2,pt 3],?_⟩
    intro x
    simp only [List.mem_cons,List.not_mem_nil,or_false,ext,pt]
    constructor <;> intro h <;> omega

theorem atom : line.atom x ↔ 4≤x 0 ∧ x 0≤7 := by
  constructor
  · intro h
    have hm := h.1
    have hn := h.2.1
    simp only [ne_eq,ext,vz] at hn
    change x 0 = 0 ∨ x 0 ≥ 4 at hm
    refine ⟨by omega,?_⟩
    by_contra bad
    apply noSub (y:=pt 4) h (by right;exact Nat.le_refl 4) (by rw [ne_eq,ext];decide)
      (by intro i;rw [show i=0 by omega];unfold pt;omega)
      ⟨0,by unfold pt;omega⟩
    right
    rw [vs];unfold pt;omega
  · intro h
    refine ⟨.inr h.1,nonzero (i:=0) (by omega),?_⟩
    intro y z hy hz eq
    simp only [line,ext,vz,va] at hy hz eq ⊢
    omega

theorem pf : line.pf x ↔ 1≤x 0 ∧ x 0≤3 := by
  constructor
  · intro h
    have hg := h.1
    simp only [line] at hg
    omega
  · intro h
    refine ⟨by simp only [line];omega,?_⟩
    intro y hy ny
    simp only [line,ne_eq,ext,vz,va] at hy ny ⊢
    omega

theorem result : line.almostSymmetric ∧ line.embeddingDimension 4 ∧ line.typeIs 3 := by
  refine ⟨⟨pt 3,frobOfTop (by simp [line,pt]) ?_,?_⟩,?_,?_⟩
  · intro x hx i
    rw [show i=0 by omega]
    simp only [line,pt] at hx ⊢
    omega
  · intro x hx ne
    rw [pf] at hx ⊢
    simp only [ne_eq,ext,pt,vs] at ne ⊢
    omega
  · refine ⟨[pt 4,pt 5,pt 6,pt 7],?_,rfl,?_⟩
    · simp [List.nodup_cons,ext,pt]
    · intro x
      simp only [List.mem_cons,List.not_mem_nil,or_false,ext,pt,atom]
      constructor <;> intro h <;> omega
  · refine ⟨[pt 1,pt 2,pt 3],?_,rfl,?_⟩
    · simp [List.nodup_cons,ext,pt]
    · intro x
      simp only [List.mem_cons,List.not_mem_nil,or_false,ext,pt,pf]
      constructor <;> intro h <;> omega

end Line

theorem plane : ∃ S : GNS 2, S.almostSymmetric ∧ S.embeddingDimension 6 ∧ S.typeIs 2 := by
  let D : Shape 2 := ⟨by decide,0,1,by decide,1,4,by decide,by decide,by decide,.inr (.inl rfl)⟩
  exact ⟨D.semigroup,D.almost,D.ed,D.typeTwo⟩

namespace Space
variable {x y : V 3}

def pt (a b c : Nat) : V 3 := fun i => if i=0 then a else if i=1 then b else c

theorem ext : x=y ↔ x 0=y 0 ∧ x 1=y 1 ∧ x 2=y 2 := by
  refine ⟨fun e => ⟨congrFun e _,congrFun e _,congrFun e _⟩,fun h => ?_⟩
  funext i
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

@[simp] theorem ptL (a b c : Nat) : pt a b c 0=a := rfl
@[simp] theorem ptM (a b c : Nat) : pt a b c 1=b := rfl
@[simp] theorem ptR (a b c : Nat) : pt a b c 2=c := rfl

def space : GNS 3 where
  mem x := 0<x 1+x 2 ∨ x 0=0 ∨ x 0=3 ∨ x 0=4 ∨ 6≤x 0
  zero := .inr (.inl rfl)
  add := by intro x y hx hy;simp only [va];omega
  finiteGaps := by
    refine ⟨[pt 1 0 0,pt 2 0 0,pt 5 0 0],?_⟩
    intro x
    simp only [List.mem_cons,List.not_mem_nil,or_false,ext,ptL,ptM,ptR]
    constructor <;> intro h <;> omega

theorem atom : space.atom x ↔
    ((x 0=3 ∨ x 0=4) ∧ x 1+x 2=0) ∨ (x 0≤2 ∧ x 1+x 2=1) := by
  constructor
  · intro h
    have hm := h.1
    have hn := h.2.1
    simp only [space,ne_eq,ext,vz] at hm hn
    have axis : x 1+x 2=0 → (x 0=3 ∨ x 0=4) := by
      intro hx
      by_contra bad
      by_cases x8 : x 0=8
      · apply noSub (y:=pt 4 0 0) h (by simp [space]) (by simp [ne_eq,ext]) _
          ⟨0,by simp;omega⟩
        · simp only [space,vs,ptL,ptM,ptR];omega
        · intro i
          rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp <;> omega
      apply noSub (y:=pt 3 0 0) h (by simp [space]) (by simp [ne_eq,ext]) _
        ⟨0,by simp;omega⟩
      · simp only [space,vs,ptL,ptM,ptR];omega
      · intro i
        rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp <;> omega
    by_cases z : x 1+x 2=0
    · exact .inl ⟨axis z,z⟩
    have first : x 0≤2 := by
      by_contra bad
      have less : ∃ i, pt 3 0 0 i < x i := by
        by_cases v : x 1=0
        · exact ⟨2,by rw [ptR];omega⟩
        · exact ⟨1,by rw [ptM];omega⟩
      apply noSub (y:=pt 3 0 0) h (by simp [space]) (by simp [ne_eq,ext]) _ less
      · simp only [space,vs,ptL,ptM,ptR];omega
      · intro i
        rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp <;> omega
    refine .inr ⟨first,?_⟩
    by_contra bad
    by_cases v : x 1=0
    · apply noSub (y:=pt 0 0 1) h (by simp [space]) (by simp [ne_eq,ext]) _
        ⟨2,by simp;omega⟩
      · simp only [space,vs,ptL,ptM,ptR];omega
      · intro i
        rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp <;> omega
    have less : ∃ i, pt 0 1 0 i < x i := by
      by_cases w : x 2=0
      · exact ⟨1,by rw [ptM];omega⟩
      · exact ⟨2,by rw [ptR];omega⟩
    apply noSub (y:=pt 0 1 0) h (by simp [space]) (by simp [ne_eq,ext]) _ less
    · simp only [space,vs,ptL,ptM,ptR];omega
    · intro i
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp <;> omega
  · intro h
    refine ⟨by simp only [space];omega,by simp only [ne_eq,ext,vz];omega,?_⟩
    intro y z hy hz eq
    simp only [space,ext,vz,va] at hy hz eq ⊢
    omega

theorem frob : space.frobenius (pt 5 0 0) := by
  apply frobOfTop (by simp [space])
  intro x hx i
  simp only [space] at hx
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp <;> omega

theorem pf : space.pf x ↔ x=pt 5 0 0 := by
  constructor
  · intro h
    have hx := h.1
    have h3 := h.2 (pt 3 0 0) (by simp [space]) (by simp [ne_eq,ext])
    have h4 := h.2 (pt 4 0 0) (by simp [space]) (by simp [ne_eq,ext])
    simp only [space,ext,ptL,ptM,ptR,va] at hx h3 h4 ⊢
    omega
  · rintro rfl
    exact (space.asFG _ frob).pfF

theorem result : space.almostSymmetric ∧ space.embeddingDimension 8 ∧ space.typeIs 1 := by
  refine ⟨⟨_,frob,fun _ h ne => False.elim (ne (pf.mp h))⟩,?_,
    (Count.singleton _).congr (fun _ => pf.symm)⟩
  refine ⟨[pt 3 0 0,pt 4 0 0,pt 0 1 0,pt 1 1 0,pt 2 1 0,pt 0 0 1,pt 1 0 1,pt 2 0 1],?_,rfl,?_⟩
  · simp [List.nodup_cons,ext]
  · intro x
    simp only [List.mem_cons,List.not_mem_nil,or_false,ext,ptL,ptM,ptR,atom]
    constructor
    · rintro (h|h|h|h|h|h|h|h) <;> omega
    · rintro (h|h)
      · rcases h.1 with r|r
        · left;omega
        · right;left;omega
      · right;right
        have s : (x 1=1 ∧ x 2=0) ∨ (x 1=0 ∧ x 2=1) := by omega
        rcases s with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b] <;> omega

end Space

/-- All the upper bounds are sharp. -/
theorem attained {d : Nat} (hd : 0<d) (hd' : d≤3) :
    ∃ S : GNS d, S.almostSymmetric ∧ S.embeddingDimension (2*d+2) ∧ S.typeIs (4-d) := by
  rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
  · exact ⟨_,Line.result⟩
  · exact plane
  · exact ⟨_,Space.result⟩

end Sharpness
end BC

#print axioms BC.Sharpness.attained
