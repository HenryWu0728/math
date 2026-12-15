import Extremal
namespace TraceIndex
namespace Certificates

variable {S T : Semigroup} {x y e g f v t n : Nat} {P D : Nat → Prop}

def Genus (S : Semigroup) (g : Nat) := Count (fun x => ¬ S.H x) g

theorem count_le {Q : Nat → Prop} (hp : Count P n) (hq : Count Q g)
    (inc : ∀ x, P x → Q x) : n≤g := by
  obtain ⟨A,nd,rfl,m⟩ := hp
  obtain ⟨G,_,rfl,k⟩ := hq
  exact shorter nd (fun _ h => (k _).mpr (inc _ ((m _).mp h)))

theorem frobenius_bound (hg : Genus S g) : S.F+1 ≤ 2*g := by
  have range : Count (fun x => x≤S.F) (S.F+1) :=
    ⟨List.range (S.F+1),by apply List.nodup_range,by apply List.length_range,
      fun t => by rw [List.mem_range,Nat.lt_succ_iff]⟩
  have sub : ∀ x, ¬S.H x → x≤S.F :=
    fun t h => Nat.le_of_not_gt (fun lt => h (S.conductor _ lt))
  obtain ⟨A,nd,le,ma⟩ := count_diff range hg sub
  obtain ⟨G,_,lg,mg⟩ := hg
  have inj : (A.map (fun x => S.F-x)).Nodup := by
    apply map_nd nd
    intro x hx y hy eq
    have := ((ma _).mp hx).1
    have := ((ma _).mp hy).1
    omega
  have inc : ∀ t, t ∈ A.map (fun x => S.F-x) → t∈G := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨lt,nn⟩ := (ma _).mp hx
    have h : S.H x := Classical.byContradiction nn
    apply (mg _).mpr
    intro k
    exact S.gap (by rw [← Nat.add_sub_of_le lt]; exact S.add h k)
  have := shorter inj inc
  rw [List.length_map] at this
  omega

theorem multiplicity_max (hg : Genus S g) (he : LeastPos S e) : e≤g+1 := by
  have pos := he.1.2
  have h := count_le (Sharp.interval_count (by omega : 1≤e)) hg (by
    intro t ht hm
    have := he.2 t ⟨hm,ht.1⟩
    exact Nat.not_le_of_gt ht.2 this)
  omega

theorem atom_upper (he : LeastPos S e) (hx : Atom S x) : x≤S.F+e := by
  by_cases lt : S.F+e<x
  · exact False.elim (hx.2 e (x-e) he.1 ⟨S.conductor _ (by omega),by omega⟩ (by omega))
  omega

theorem bit_bound (hg : Genus S g) (he : LeastPos S e) (hx : Atom S x) (small : g≤40) :
    x≤3*g ∧ x<128 := by
  have := frobenius_bound hg
  have := multiplicity_max hg he
  have := atom_upper he hx
  omega

def Child (S T : Semigroup) (x : Nat) :=
  S.F<x ∧ Atom S x ∧ ∀ y, T.H y ↔ S.H y ∧ y≠x

theorem child_exists (hx : Atom S x) (gt : S.F<x) : ∃ T, Child S T x := by
  let P := fun y => S.H y ∧ y≠x
  have add : ∀ {u v}, P u → P v → P (u+v) := by
    rintro u v ⟨hu,ne⟩ ⟨hv,nv⟩
    refine ⟨S.add hu hv,?_⟩
    intro eq
    exact hx.2 u v ⟨hu,by omega⟩ ⟨hv,by omega⟩ eq.symm
  let H : Semigroup := ⟨P,⟨S.zero,by omega⟩,add,x,fun h => h.2 rfl,
    fun _ lt => ⟨S.conductor _ (by omega),by omega⟩⟩
  exact ⟨H,gt,hx,fun _ => Iff.rfl⟩

theorem recover_parent (h : Child S T x) :
    T.F=x ∧ ∀ y, S.H y ↔ T.H y ∨ y=T.F := by
  obtain ⟨gt,hx,mem⟩ := h
  have lt : x≤T.F := Nat.le_of_not_gt (fun h => ((mem _).mp (T.conductor _ h)).2 rfl)
  have le : T.F≤x := Nat.le_of_not_gt (fun h => T.gap ((mem _).mpr
    ⟨S.conductor _ (by omega),by omega⟩))
  refine ⟨by omega,?_⟩
  intro y
  rw [mem]
  by_cases eq : y=x
  · subst y; exact ⟨fun _ => .inr (by omega),fun _ => hx.1.1⟩
  exact ⟨fun hy => .inl ⟨hy,eq⟩,fun hy => hy.elim And.left (by intro hh; omega)⟩

theorem new_atom (h : Child S T x) (he : LeastPos S e) (large : e<x)
    (hy : Atom T y) (old : ¬Atom S y) : y=x+e := by
  have eq := h.2.2
  have my : M S y := ⟨((eq _).mp hy.1.1).1,hy.1.2⟩
  have split : ∃ u v, M S u ∧ M S v ∧ y=u+v := by
    apply Classical.byContradiction
    intro hn
    exact old ⟨my,fun u v hu hv e => hn ⟨u,v,hu,hv,e⟩⟩
  obtain ⟨u,v,hu,hv,ey⟩ := split
  have l := he.2 _ hu
  have r := he.2 _ hv
  have low : x+e≤y := by
    by_cases h1 : u=x
    · omega
    by_cases h2 : v=x
    · omega
    exact False.elim (hy.2 u v ⟨(eq _).mpr ⟨hu.1,h1⟩,hu.2⟩
      ⟨(eq _).mpr ⟨hv.1,h2⟩,hv.2⟩ ey)
  have top := (recover_parent h).1
  by_cases lt : x+e<y
  · exact False.elim (hy.2 e (y-e) ⟨(eq _).mpr ⟨he.1.1,by omega⟩,he.1.2⟩
      ⟨T.conductor _ (by omega),by omega⟩ (by omega))
  omega

theorem ordinary (he : LeastPos S e) (gt : S.F<e) :
    ∀ x, S.H x ↔ x=0 ∨ e≤x := by
  intro t
  constructor
  · intro ht
    by_cases z : t=0
    · exact .inl z
    exact .inr (he.2 _ ⟨ht,by omega⟩)
  rintro (rfl|h)
  · exact S.zero
  exact S.conductor _ (by omega)


theorem step_iterate (up : ∀ t, P t → P (t+e)) (h : P x) (n : Nat) : P (x+e*n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc]; exact up _ ih

theorem upper (ep : 0<e) (up : ∀ t, P t → P (t+e)) (hx : P x)
    (rem : x%e=y%e) (le : x≤y) : P y := by
  have ex := Nat.mod_add_div x e
  have ey := Nat.mod_add_div y e
  have cmp : x/e≤y/e := Nat.le_of_not_gt (fun lt => by
    have := Nat.mul_lt_mul_of_pos_left lt ep
    omega)
  have eq : x+e*(y/e-x/e)=y := by
    have h : e*(x/e)+e*(y/e-x/e)=e*(y/e) := by
      rw [← Nat.mul_add,Nat.add_sub_of_le cmp]
    omega
  rw [← eq]
  exact step_iterate up hx _

def Minimum (P : Nat → Prop) (e x : Nat) :=
  P x ∧ ∀ y, P y → y%e=x%e → x≤y

theorem predecessor_test (ep : 0<e) (up : ∀ t, P t → P (t+e)) :
    Minimum P e x ↔ P x ∧ (x<e ∨ ¬P (x-e)) := by
  constructor
  · rintro ⟨hx,lo⟩
    refine ⟨hx,?_⟩
    by_cases h : x<e
    · exact .inl h
    right
    intro hh
    have rem : (x-e)%e=x%e := by
      have eq := Nat.add_mod_right (x-e) e
      rw [Nat.sub_add_cancel (by omega)] at eq
      exact eq.symm
    have := lo _ hh rem
    omega
  rintro ⟨hx,hn⟩
  refine ⟨hx,?_⟩
  intro y hy rem
  by_cases lt : y<x
  · have ex := Nat.mod_add_div x e
    have ey := Nat.mod_add_div y e
    have le : y/e<x/e := Nat.lt_of_mul_lt_mul_left (show e*(y/e)<e*(x/e) by omega)
    have h := Nat.mul_le_mul_left e le
    rw [Nat.mul_succ] at h
    have eq : y%e=(x-e)%e := by
      have eq := Nat.add_mod_right (x-e) e
      rw [Nat.sub_add_cancel (by omega)] at eq
      omega
    exact False.elim ((hn.resolve_left (by omega)) (upper ep up hy eq (by omega)))
  omega

def TranslateD (P D : Nat → Prop) (x : Nat) := ∃ t, D t ∧ ∃ y, P y ∧ x=y+t
def ColonD (P D : Nat → Prop) (x : Nat) := ∀ t, D t → P (x+t)

theorem translated_minimum (ep : 0<e)
    (w : Nat → Nat) (minima : ∀ i, i<e → Minimum P e (w i) ∧ (w i)%e=i) :
    Minimum (TranslateD P D) e x ↔
      (∃ t i, D t ∧ i<e ∧ x=w i+t) ∧
      ∀ t i, D t → i<e → (w i+t)%e=x%e → x≤w i+t := by
  constructor
  · rintro ⟨⟨t,ht,y,hy,ex⟩,mn⟩
    have r := minima _ (Nat.mod_lt y ep)
    have small := r.1.2 y hy r.2.symm
    have rem : (w (y%e)+t)%e=x%e := by rw [ex,Nat.add_mod,Nat.add_mod y,r.2]
    have := mn _ ⟨t,ht,_,r.1.1,rfl⟩ rem
    refine ⟨⟨t,y%e,ht,Nat.mod_lt _ ep,by omega⟩,?_⟩
    exact fun t i ht hi => mn _ ⟨t,ht,_,(minima _ hi).1.1,rfl⟩
  rintro ⟨⟨t,i,ht,hi,ex⟩,le⟩
  refine ⟨⟨t,ht,_,(minima _ hi).1.1,ex⟩,?_⟩
  rintro z ⟨u,hu,y,hy,rfl⟩ rem
  have r := minima _ (Nat.mod_lt y ep)
  have small := r.1.2 _ hy r.2.symm
  have re : (w (y%e)+u)%e=x%e := by rw [← rem,Nat.add_mod,Nat.add_mod y,r.2]
  have := le _ _ hu (Nat.mod_lt _ ep) re
  omega

theorem colon_minimum (ep : 0<e) (up : ∀ t, P t → P (t+e)) (zero : D 0)
    (w : Nat → Nat) (minima : ∀ i, i<e → Minimum P e (w i) ∧ (w i)%e=i) :
    Minimum (ColonD P D) e x ↔
      (∀ t, D t → w ((x+t)%e)≤x+t) ∧ ∃ t, D t ∧ w ((x+t)%e)=x+t := by
  constructor
  · intro h
    have m := h.1
    have u : ∀ t, ColonD P D t → ColonD P D (t+e) := by
      intro y hy t ht
      rw [Nat.add_right_comm]; exact up _ (hy t ht)
    have bad := ((predecessor_test ep u).mp h).2
    have witness : ∃ t, D t ∧ Minimum P e (x+t) := by
      by_cases lo : x<e
      · exact ⟨0,zero,(predecessor_test ep up).mpr ⟨m 0 zero,.inl lo⟩⟩
      apply Classical.byContradiction
      intro hn
      apply bad.resolve_left lo
      intro t ht
      apply Classical.byContradiction
      intro no
      exact hn ⟨t,ht,(predecessor_test ep up).mpr ⟨m _ ht,.inr (by
        rw [show x+t-e=x-e+t by omega]; exact no)⟩⟩
    obtain ⟨t,ht,mn⟩ := witness
    have low : ∀ v, D v → w ((x+v)%e)≤x+v := by
      intro v hv
      have r := minima _ (Nat.mod_lt (x+v) ep)
      exact r.1.2 _ (m _ hv) r.2.symm
    have r := minima _ (Nat.mod_lt (x+t) ep)
    exact ⟨low,t,ht,Nat.le_antisymm (low _ ht) (mn.2 _ r.1.1 r.2)⟩
  rintro ⟨b,⟨t,ht,eq⟩⟩
  constructor
  · intro v hv
    have r := minima _ (Nat.mod_lt (x+v) ep)
    exact upper ep up r.1.1 r.2 (b _ hv)
  intro y hy rem
  have r := minima _ (Nat.mod_lt (x+t) ep)
  have h := r.1.2 _ (hy _ ht) (by rw [r.2,Nat.add_mod,Nat.add_mod x,rem])
  omega

end Certificates
end TraceIndex
