import Residues
namespace TraceIndex
variable {S : Semigroup} {e v n i j x y z t d : Nat} {G : List Nat}

def Over (S : Semigroup) (x : Nat) := ∃ k, Power S k x
def Rad (S : Semigroup) (x : Nat) := Over S x ∧ 0<x

inductive RadPow (S : Semigroup) : Nat → Nat → Prop
  | zero : RadPow S 0 0
  | step {x y n} : Rad S x → RadPow S n y → RadPow S (n+1) (x+y)

def Principal (S : Semigroup) (e : Nat) :=
  ∀ x, M S x → ∃ y, Over S y ∧ x=e+y

/-- After factoring out t^e, the exponents outside e+Over and n^v
must lift through the maximal ideal. -/
def Surj (S : Semigroup) (e v : Nat) :=
  ∀ x, Bottom (Over S) e x → ¬ RadPow S v x → M S (e+x)

def Arithmetic (S : Semigroup) (e d v : Nat) :=
  ∀ x, Atom S x ↔ InAP e d v x

theorem over_h (h : S.H x) : Over S x := ⟨0,0,x,.nil,h,by omega⟩
theorem over_b (h : B S x) : Over S x := ⟨1,power_of_sum (.cons h .nil)⟩
theorem over_add (hx : Over S x) (hy : Over S y) : Over S (x+y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i+j,power_product hi hj⟩

theorem over_mul (hx : Over S x) (i : Nat) : Over S (i*x) := by
  induction i with
  | zero => rw [Nat.zero_mul]; exact over_h S.zero
  | succ i ih => rw [Nat.succ_mul]; exact over_add ih hx

theorem over_bottom (he : 0<e) (hi : i<e) (S : Semigroup) :
    ∃ x, Bottom (Over S) e x ∧ x%e=i := by
  let y := i+e*(S.F+1)
  have hm := Nat.mul_le_mul_right (S.F+1) he
  rw [Nat.one_mul] at hm
  have hh : Over S y := over_h (S.conductor _ (by unfold y; omega))
  have hy : y%e=i := by unfold y; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  obtain ⟨x,⟨hx,ex⟩,mn⟩ := least (P := fun t => Over S t ∧ t%e=i) (x := y) ⟨hh,hy⟩
  refine ⟨x,⟨hx,?_⟩,ex⟩
  rintro ⟨z,hz,ez⟩
  have rem : z%e=i := by rw [ez,Nat.add_mod_right] at ex; exact ex
  have := mn z ⟨hz,rem⟩
  omega

theorem bottom_piece (hx : Bottom (Over S) e (x+y)) (h1 : Over S x) (h2 : Over S y) :
    Bottom (Over S) e x := by
  refine ⟨h1,?_⟩
  rintro ⟨z,hz,ez⟩
  exact hx.2 ⟨_,over_add hz h2,by omega⟩

theorem lift_atom (hpr : Principal S e) (hx : Bottom (Over S) e x)
    (hm : M S (e+x)) : Atom S (e+x) := by
  refine ⟨hm,?_⟩
  intro u w hu hw he
  obtain ⟨y,hy,ey⟩ := hpr u hu
  obtain ⟨z,hz,ez⟩ := hpr w hw
  exact hx.2 ⟨_,over_add hy hz,by omega⟩

theorem missing_lift (he : LeastPos S e) (hg : Atoms S G) (gt : G.length<e)
    (pr : Principal S e) :
    ∃ x, Bottom (Over S) e x ∧ ¬ M S (e+x) ∧
      ∀ y, Bottom (Over S) e y → y<x → Atom S (e+y) := by
  have ex : ∃ x, Bottom (Over S) e x ∧ ¬ M S (e+x) := by
    by_cases hh : ∃ x, Bottom (Over S) e x ∧ ¬ M S (e+x)
    · exact hh
    have le := shorter (A := List.range e) (B := G.map (fun x => (x-e)%e))
      (by apply List.nodup_range) (by
        intro i hi
        obtain ⟨x,hx,ex⟩ := over_bottom he.1.2 (List.mem_range.mp hi) S
        have hm := Classical.byContradiction (fun hn => hh ⟨x,hx,hn⟩)
        exact List.mem_map.mpr ⟨e+x,(hg.2 _).mpr (lift_atom pr hx hm),by
          rw [show e+x-e=x by omega]; exact ex⟩)
    rw [List.length_range,List.length_map] at le
    omega
  obtain ⟨z,hz⟩ := ex
  obtain ⟨x,⟨hx,hn⟩,mn⟩ := least (P := fun t => Bottom (Over S) e t ∧ ¬ M S (e+t)) hz
  exact ⟨x,hx,hn,fun y hy lt => lift_atom pr hy (Classical.byContradiction
    (fun h => Nat.not_le_of_gt lt (mn y ⟨hy,h⟩)))⟩

theorem rad_mem (hx : RadPow S n x) : Over S x := by
  induction hx with
  | zero => exact over_h S.zero
  | step hu _ ih => exact over_add hu.1 ih

theorem rad_pos (hx : RadPow S n x) (hn : 0<n) : 0<x := by
  cases hx with
  | zero => omega
  | step hu _ => have := hu.2; omega

/-- N proper prefixes require N separate slots in the atom list. -/
theorem prefix_length (hs : RadPow S n x)
    (inc : ∀ z, Over S z → z<x → (∃ t, Over S t ∧ x=z+t) → y+z ∈ G) :
    n ≤ G.length := by
  induction hs generalizing G y with
  | zero => omega
  | @step u w n hu hw ih =>
    have pu := hu.2
    have my : y ∈ G := inc 0 (over_h S.zero) (by omega)
      ⟨_,over_add hu.1 (rad_mem hw),by omega⟩
    have hh := ih (G := G.erase y) (y := y+u) (by
      rintro z hz lt ⟨t,ht,et⟩
      apply (List.mem_erase_of_ne (by omega : y+u+z ≠ y)).mpr
      rw [Nat.add_assoc]
      exact inc _ (over_add hu.1 hz) (by omega) ⟨t,ht,by omega⟩)
    rw [List.length_erase_of_mem my] at hh
    have : 0<G.length := by cases G with
      | nil => simp at my
      | cons => simp
    omega

theorem uniform_rad (hs : RadPow S n x) (hn : 0<n)
    (all : ∀ u t, Rad S u → RadPow S (n-1) t → x=u+t → u=d) : x=n*d := by
  induction hs with
  | zero => omega
  | @step u w m hu hw ih =>
    have ed := all u w hu hw rfl
    have ew : w=m*d := by
      by_cases hm : 0<m
      · apply ih hm
        intro v z hv hz eq
        have h' := RadPow.step hu hz
        rw [show m-1+1=m by omega] at h'
        exact all _ _ hv h' (by omega)
      cases hw with
      | zero => simp
      | step => omega
    rw [Nat.succ_mul]; omega

theorem first_compare (hg : Atoms S G) (len : G.length=n+1)
    (hx : Bottom (Over S) e x)
    (all : ∀ y, Bottom (Over S) e y → y<x → Atom S (e+y))
    (hu : Rad S y) (hw : RadPow S n z) (eq : x=y+z)
    (hd : Bottom (Over S) e d) (pd : 0<d) : y ≤ d := by
  by_cases lt : d<y
  · have py := hu.2
    have ex : e ∈ G := (hg.2 _).mpr (all 0 (bottom_piece (x:=0) (y:=x)
      (by simpa using hx) (over_h S.zero) hx.1) (by omega))
    have ed := (hg.2 _).mpr (all _ hd (by omega))
    have ed' := (List.mem_erase_of_ne (by omega : e+d ≠ e)).mpr ed
    have le := prefix_length hw (y := e+y) (G := (G.erase e).erase (e+d)) (by
      rintro u h lt' ⟨v,hv,ev⟩
      apply (List.mem_erase_of_ne (by omega : e+y+u ≠ e+d)).mpr
      apply (List.mem_erase_of_ne (by omega : e+y+u ≠ e)).mpr
      rw [Nat.add_assoc]
      apply (hg.2 _).mpr
      apply all _ _ (by omega)
      exact bottom_piece (y := v) (by rwa [show y+u+v=x by omega]) (over_add hu.1 h) hv)
    rw [List.length_erase_of_mem ed',List.length_erase_of_mem ex] at le
    have nd : (G.erase e).length>0 := by
      generalize G.erase e = H at *
      cases H with
      | nil => simp at ed'
      | cons => simp
    rw [List.length_erase_of_mem ex] at nd
    omega
  omega

theorem intrinsic_forward (he : LeastPos S e) (hg : Atoms S G)
    (gt : G.length<e) (pr : Principal S e) (sur : Surj S e G.length) :
    ∃ d, 0<d ∧ Arithmetic S e d G.length := by
  obtain ⟨x,hx,bad,all⟩ := missing_lift he hg gt pr
  have hpow : RadPow S G.length x := Classical.byContradiction (fun h => bad (sur _ hx h))
  have px : 0<x := by
    by_cases h0 : x=0
    · rw [h0] at bad; exact False.elim (bad he.1)
    omega
  generalize hlen : G.length=n at hpow
  have hp : 0<n := by cases hpow <;> omega
  have first : ∃ d z, Rad S d ∧ RadPow S (n-1) z ∧ x=d+z := by
    cases hpow with
    | zero => omega
    | step hu hw => exact ⟨_,_,hu,hw,rfl⟩
  obtain ⟨d,z,hd,hz,ez⟩ := first
  have bh := bottom_piece (x:=d) (y:=z) (by rwa [← ez]) hd.1 (rad_mem hz)
  have eq := uniform_rad hpow hp (d:=d) (by
    intro u t hu ht et
    have bu := bottom_piece (x:=u) (y:=t) (by rwa [← et]) hu.1 (rad_mem ht)
    exact Nat.le_antisymm
      (first_compare hg (by omega : G.length=n-1+1) hx all hu ht et bh hd.2)
      (first_compare hg (by omega : G.length=n-1+1) hx all hd hz ez bu hu.2))
  let A := (List.range n).map (fun i => e+i*d)
  have inc : ∀ t, t ∈ A → t ∈ G := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    have lt := List.mem_range.mp hi
    have hm := Nat.mul_lt_mul_of_pos_right lt hd.2
    refine (hg.2 _).mpr (all _ ?_ (by omega))
    refine bottom_piece (y := (n-i)*d) ?_ (over_mul hd.1 i) (over_mul hd.1 (n-i))
    rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt lt),← eq]
    exact hx
  have nd : A.Nodup := map_nd (by apply List.nodup_range)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd.2 (Nat.add_left_cancel h))
  have exactA : ∀ t, t ∈ G → t ∈ A := by
    intro t ht
    by_cases h : t ∈ A
    · exact h
    have le := shorter (B := G) (List.nodup_cons.mpr ⟨h,nd⟩)
      (fun y hy => by rcases List.mem_cons.mp hy with rfl|h'; exact ht; exact inc _ h')
    simp [A] at le; omega
  refine ⟨d,hd.2,?_⟩
  intro t
  rw [← hg.2]
  constructor
  · intro ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (exactA _ ht)
    exact ⟨i,List.mem_range.mp hi,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact inc _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

end TraceIndex
