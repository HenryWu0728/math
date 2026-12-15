import ConeRules
namespace TraceIndex
namespace Sharp
variable {S : Semigroup} {e L d q s f F i x : Nat}

structure Family (S : Semigroup) (q s d e L f F : Nat) : Prop where
  qpos : 2≤q
  off : s<d
  size : L=s+(q+2)*d
  large : L<e
  last : F=e+L
  second : F=f+d
  frob : S.F=F
  mem : ∀ x, S.H x ↔ x=0 ∨ (e≤x ∧ x≠f ∧ x≠F)

theorem exists_family (hq : 2≤q) (hs : s<d) (el : L=s+(q+2)*d) (he : L<e) :
    ∃ S, Family S q s d e L (e+L-d) (e+L) := by
  have h := Nat.mul_le_mul_right d (show 4≤q+2 by omega)
  let P := fun x => x=0 ∨ (e≤x ∧ x≠e+L-d ∧ x≠e+L)
  have add : ∀ {x y}, P x → P y → P (x+y) := by
    intro x y hx hy; unfold P at *; omega
  let H : Semigroup := ⟨P,.inl rfl,add,e+L,by unfold P; omega,
    by intro x hx; unfold P; omega⟩
  exact ⟨H,hq,hs,el,he,rfl,by omega,rfl,fun _ => Iff.rfl⟩

variable (W : Family S q s d e L f F)
include W

theorem sizes : 4*d≤L ∧ 0<d ∧ L<e ∧ F=e+L ∧ F=f+d := by
  have := W.qpos
  have := W.off
  have := W.size
  have := Nat.mul_le_mul_right d (show 4≤q+2 by omega)
  exact ⟨by omega,by omega,W.large,W.last,W.second⟩

theorem positive : M S x ↔ e≤x ∧ x≠f ∧ x≠F := by
  have := sizes W
  rw [M,W.mem]
  omega

theorem least_pos : LeastPos S e := by
  have := sizes W
  exact ⟨(positive W).mpr (by omega),fun _ h => ((positive W).mp h).1⟩

theorem atoms : Atom S x ↔ e≤x ∧ x<2*e ∧ x≠f ∧ x≠F := by
  have := sizes W
  constructor
  · rintro ⟨hm,hn⟩
    have h := (positive W).mp hm
    by_cases big : 2*e≤x
    · have cut : ∀ u, M S u → u<x → ¬ M S (x-u) :=
        fun u hu lt hv => hn u (x-u) hu hv (by omega)
      have c0 := cut e (least_pos W).1 (by omega)
      have c1 := cut (e+1) ((positive W).mpr (by omega)) (by omega)
      have c2 := cut (e+2) ((positive W).mpr (by omega)) (by omega)
      rw [positive W] at c0 c1 c2
      omega
    omega
  intro h
  refine ⟨(positive W).mpr (by omega),?_⟩
  intro u v hu hv
  rw [positive W] at hu hv
  omega

theorem pf : PF S x ↔ (L<x ∧ x<e) ∨ x=f ∨ x=F := by
  have := sizes W
  constructor
  · rintro ⟨hg,hh⟩
    rw [W.mem] at hg
    by_cases h : x≤L
    · by_cases hd : x=d
      · have hm := hh (f-d) ((positive W).mpr (by omega))
        rw [W.mem] at hm
        omega
      have hm := hh (F-x) ((positive W).mpr (by omega))
      rw [W.mem] at hm
      omega
    omega
  intro hx
  refine ⟨by rw [W.mem]; omega,?_⟩
  intro y hy
  rw [positive W] at hy
  rw [W.mem]
  omega

theorem offsets : B S x ↔ x=0 ∨ x=d ∨ (L<x ∧ x<e) := by
  have := sizes W
  constructor
  · rintro ⟨t,h,eq⟩
    rw [W.frob] at eq
    rw [pf W] at h
    omega
  intro h
  exact ⟨F-x,(pf W).mpr (by omega),by rw [W.frob]; omega⟩

theorem simple : Simple S d := by
  have := sizes W
  refine ⟨(offsets W).mpr (by omega),by omega,?_⟩
  intro c hc
  rcases (offsets W).mp hc with rfl|eq|h
  · exact .inl (fun _ hm => hm)
  · exact .inr ⟨0,fun _ hm => hm,eq⟩
  exact .inl (pf_preserves ((pf W).mpr (.inl h)))

theorem block : Block S d q (e+s) := by
  have := sizes W
  have := W.off
  have eq : f=e+s+(q+1)*d := by
    have := W.size
    rw [Nat.succ_mul (q+1)] at this
    omega
  constructor
  · intro i hi
    have := Nat.mul_lt_mul_of_pos_right (show i<q+1 by omega) (show 0<d by omega)
    rw [positive W]
    omega
  · intro x hx
    rw [positive W] at hx
    omega
  rw [positive W]
  omega

theorem index : Index S q := by
  have hq := W.qpos
  have := sizes W
  have ef : f=e+s+(q+1)*d := by
    have := W.size
    rw [Nat.succ_mul (q+1)] at this
    omega
  have sm := simple W
  have bk := block W
  constructor
  · intro x hx
    rw [trace_runs sm (by omega : 1≤q)]
    by_cases run : Run S d q x
    · exact ⟨x,0,run,by omega,by simp⟩
    have hf : ∃ j, 1≤j ∧ j≤q ∧ x+j*d=f := by
      apply Classical.byContradiction
      intro no
      apply run
      intro i hi
      cases i with
      | zero => simpa using hx
      | succ i =>
        have ne : x+(i+1)*d≠f := fun he => no ⟨i+1,by omega,hi,he⟩
        have prev : x+i*d≠f := by
          by_cases h : i=0
          · rw [h,Nat.zero_mul]; have := (positive W).mp hx; omega
          exact fun he => no ⟨i,by omega,by omega,he⟩
        have := (positive W).mp hx
        rw [positive W,Nat.succ_mul]
        rw [Nat.succ_mul] at ne
        omega
    obtain ⟨j,hj,le,ej⟩ := hf
    have eq : (q+1-j)*d+j*d=(q+1)*d := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
    exact ⟨e+s,q+1-j,bk.run,by omega,by omega⟩
  intro cov
  have := (block_iff sm (by omega : 1≤q+1) bk (by omega : 0≤q)).mp (cov _ (bk.run _ (by omega)))
  omega


omit W in
theorem interval_count {l k : Nat} (le : l≤k) :
    Count (fun t => l≤t ∧ t<k) (k-l) := by
  obtain ⟨A,nd,lg,m⟩ := count_ap l (k-l) (by decide : 0<1)
  refine ⟨A,nd,lg,?_⟩
  intro x
  rw [m,InAP]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [Nat.mul_one]
    omega
  intro h
  exact ⟨x-l,by omega,by rw [Nat.mul_one]; omega⟩

omit W in
theorem two_count {x y : Nat} (lt : x<y) : Count (fun t => t=x ∨ t=y) 2 :=
  ⟨[x,y],by simp; omega,rfl,by simp⟩

theorem dimension : Count (Atom S) (e-2) := by
  have := sizes W
  have ct := count_diff (interval_count (by omega : e≤2*e)) (two_count (by omega : f<F))
    (by intro x hx; omega)
  have eq : Atom S=(fun t => (e≤t ∧ t<2*e) ∧ ¬(t=f ∨ t=F)) := by
    funext t
    apply propext
    rw [atoms W]
    omega
  rw [eq]
  rwa [show 2*e-e=e by omega] at ct

theorem type_count : Count (B S) (e-L+1) := by
  have := sizes W
  rw [show e-L+1=2+(e-(L+1)) by omega]
  apply count_union (two_count (by omega : 0<d)) (interval_count (by omega : L+1≤e))
  · intro t h k; omega
  intro t; rw [offsets W]; omega

theorem sharpness :
    LeastPos S e ∧ Index S q ∧ Count (Atom S) (e-2) ∧ Count (B S) (e-L+1) ∧
    (e-2)+1-(e-L+1)-q=s+(q+2)*(d-1) := by
  refine ⟨least_pos W,index W,dimension W,type_count W,?_⟩
  have := sizes W
  have := W.size
  have eq : (q+2)*(d-1)+(q+2)=(q+2)*d := by rw [← Nat.mul_succ,show (d-1).succ=d by omega]
  omega

omit W in
theorem example_7_3 (hq : 2≤q) (hs : s<d) (el : L=s+(q+2)*d) (he : L<e) :
    ∃ S, LeastPos S e ∧ Index S q ∧ Count (Atom S) (e-2) ∧ Count (B S) (e-L+1) ∧
      (e-2)+1-(e-L+1)-q=s+(q+2)*(d-1) := by
  obtain ⟨H,h⟩ := exists_family hq hs el he
  exact ⟨H,sharpness h⟩

omit W in
theorem every_dimension {v : Nat} (hq : 2≤q) (hv : q+1≤v) :
    ∃ S r, LeastPos S (v+2) ∧ Index S q ∧ Count (Atom S) v ∧ Count (B S) r ∧ r+q=v+1 := by
  obtain ⟨S,m,idx,ct,hr,_⟩ := example_7_3 hq (by decide : 0<1)
    (by simp : q+2=0+(q+2)*1) (by omega : q+2<v+2)
  exact ⟨S,_,m,idx,ct,hr,by omega⟩

omit W in
theorem every_strict_dimension {v : Nat} (hq : 2≤q) (hv : 2*q+4≤v) :
    ∃ S r, LeastPos S (v+2) ∧ Index S q ∧ Count (Atom S) v ∧ Count (B S) r ∧ r+q+q+2=v ∧
      Block S 2 q (v+3) := by
  obtain ⟨S,h⟩ := exists_family hq (by decide : 1<2)
    (by omega : 2*q+5=1+(q+2)*2) (by omega : 2*q+5<v+2)
  exact ⟨S,_,least_pos h,index h,dimension h,type_count h,by omega,block (e:=v+2) (s:=1) h⟩

end Sharp
end TraceIndex
