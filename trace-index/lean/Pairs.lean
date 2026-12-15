import TypeThree
namespace TraceIndex
variable {S T : Semigroup} {q a b d n p h e l f x y : Nat}

def Admissible (q e d : Nat) :=
  (∃ l, 1≤l ∧ e=l*q+4) ∧ 0<d ∧ d%2=1 ∧ Nat.gcd e d=1

def Classified3 (S : Semigroup) (q : Nat) :=
  Count (Atom S) (q+2) ∧ Index S q ∧ Count (B S) 3

def Invariants (S : Semigroup) (e d : Nat) :=
  LeastPos S e ∧ B S d ∧ 0<d ∧ ∀ x, B S x → 0<x → d≤x

theorem odd_step (co : Nat.gcd a d=1) (ha : 2 ∣ a) : d%2=1 := by
  by_cases h : d%2=0
  · have k := Nat.dvd_gcd ha (Nat.dvd_of_mod_eq_zero h)
    rw [co] at k
    have := Nat.le_of_dvd (by decide : 0<1) k
    omega
  omega

theorem Row3.admissible (r : Row3 q a d b) (dp : 0<d) (co : Nat.gcd a d=1) :
    Admissible q a d := by
  rcases r with ⟨n,h,_,hh,_,he,ea⟩|⟨p,hp,_,ea⟩
  · refine ⟨⟨h-1,by omega,ea⟩,dp,?_,co⟩
    by_cases hodd : d%2=1
    · exact hodd
    have dv : 2 ∣ h-1 := ⟨(h-1)/2,by omega⟩
    apply odd_step co
    rw [ea]
    obtain ⟨k,hk⟩ := dv
    rw [hk,Nat.mul_assoc]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) (by decide)
  refine ⟨⟨2*(p-1),by omega,by rw [Nat.mul_assoc]; omega⟩,dp,odd_step co ?_,co⟩
  rw [ea]; exact Nat.dvd_mul_right _ _

theorem Admissible.row (ad : Admissible q e d) : ∃ b, Row3 q e d b := by
  obtain ⟨⟨l,hl,ea⟩,dp,odd,_⟩ := ad
  by_cases parity : l%2=1
  · let n := (l+d+2)/2
    have hn : 2≤n := by unfold n; omega
    have he : l+1+d+1=2*n := by unfold n; omega
    have le := Nat.mul_le_mul_left n (show 2≤e by omega)
    rw [Nat.mul_two] at le
    exact ⟨n*e-d,.inl ⟨n,l+1,hn,by omega,by omega,he,by simpa using ea⟩⟩
  let p := l/2+1
  have eq : l=2*(p-1) := by unfold p; omega
  rw [eq,Nat.mul_assoc] at ea
  exact ⟨_,.inr ⟨p,by unfold p; omega,rfl,by omega⟩⟩

theorem Row3.unique (hq : 2≤q) (dp : 0<d) (co : Nat.gcd a d=1)
    (r : Row3 q a d x) (s : Row3 q a d y) : x=y := by
  have odd := (r.admissible dp co).2.2.1
  have coef : ∀ i j, a=i*q+4 → a=j*q+4 → i=j := by
    intro i j hi hj
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0<q) (by omega : i*q=j*q)
  rcases r with ⟨n,h,_,hh,ex,eh,ea⟩|⟨p,hp,ex,ea⟩ <;>
    rcases s with ⟨m,k,_,hk,ey,ek,ea'⟩|⟨t,ht,ey,ea'⟩
  · have := coef _ _ ea ea'
    rw [show n=m by omega] at ex
    omega
  · have := coef _ (2*(t-1)) ea (by rw [Nat.mul_assoc]; omega)
    omega
  · have := coef (2*(p-1)) _ (by rw [Nat.mul_assoc]; omega) ea'
    omega
  have := coef (2*(p-1)) (2*(t-1)) (by rw [Nat.mul_assoc]; omega) (by rw [Nat.mul_assoc]; omega)
  rw [show p=t by omega] at ex
  omega

theorem invariants_unique (h : Invariants S e d) (k : Invariants S f l) :
    e=f ∧ d=l :=
  ⟨Nat.le_antisymm (h.1.2 _ k.1.1) (k.1.2 _ h.1.1),
   Nat.le_antisymm (h.2.2.2 _ k.2.1 k.2.2.1) (k.2.2.2 _ h.2.1 h.2.2.1)⟩

theorem classified_pair (hq : 2≤q) (f : Family S q a d b) (r : Row3 q a d b) :
    Classified3 S q ∧ Invariants S a d := by
  have v := sufficiency hq f
  exact ⟨⟨layout_count v.layout f.positive v.outside,v.index,(type_three_iff hq f).mpr r⟩,
    mult_three hq f r,v.simple.1,f.positive,fun _ => least_offset hq f⟩

theorem classified_form (hq : 2≤q) (h : Classified3 S q) :
    ∃ a d b, Family S q a d b ∧ Row3 q a d b ∧ Invariants S a d := by
  obtain ⟨a,d,b,f⟩ := (four_families S hq).mp ⟨h.1,h.2.1⟩
  have r := (type_three_iff hq f).mp h.2.2
  exact ⟨a,d,b,f,r,(classified_pair hq f r).2⟩

/-- The graph of the bijection in Corollary 4.3 is total and single-valued
in both directions. -/
theorem corollary_4_3 (hq : 2≤q) :
    (∀ S e, Count (Atom S) (q+2) → Index S q → LeastPos S e → q+4≤e) ∧
    (∀ S, Classified3 S q → ∃ e d, Admissible q e d ∧ Invariants S e d ∧
      ∀ f l, Invariants S f l → e=f ∧ d=l) ∧
    (∀ e d, Admissible q e d → ∃ S, Classified3 S q ∧ Invariants S e d ∧
      ∀ T, Classified3 T q → Invariants T e d → S=T) := by
  refine ⟨?_,?_,?_⟩
  · rintro S e ⟨G,nd,lg,mg⟩ idx he
    have := multiplicity_bound he idx hq (G:=G) ⟨nd,mg⟩
    omega
  · intro S h
    obtain ⟨a,d,b,f,r,inv⟩ := classified_form hq h
    exact ⟨a,d,r.admissible f.positive f.coprime,inv,fun _ _ => invariants_unique inv⟩
  intro e d ad
  obtain ⟨b,r⟩ := ad.row
  obtain ⟨S,f⟩ := family_exists hq ad.2.1 ad.2.2.2 r.parameters
  obtain ⟨h,inv⟩ := classified_pair hq f r
  refine ⟨S,h,inv,?_⟩
  intro T ht it
  obtain ⟨a,l,x,k,s,ik⟩ := classified_form hq ht
  obtain ⟨rfl,rfl⟩ := invariants_unique it ik
  obtain rfl := Row3.unique hq f.positive f.coprime r s
  exact same_generated f.generated k.generated

end TraceIndex
