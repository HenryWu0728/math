import Filtration
namespace TraceIndex
variable {S : Semigroup} {q e a b d n p i j x y u v k w g : Nat}

theorem word_pos (L : Layout S q a d b) (hx : M S x) :
    ∃ u v k, 1≤u+v ∧ x=u*a+v*b+k*d := by
  obtain ⟨u,k,v,hk,ex⟩ := collected L hx.1
  refine ⟨u,v,k,?_,by omega⟩
  by_cases hu : u=0
  · subst u
    simp at hk
    rw [hk] at ex
    by_cases hv : v=0
    · rw [hv] at ex; simp at ex; have := hx.2; omega
    omega
  omega

theorem depth_word (L : Layout S q a d b) (sm : Simple S d) (hx : Deep S x) :
    ∃ u v k, 2≤u+v ∧ x=u*a+v*b+k*d := by
  obtain ⟨r,s,n,t,hr,hs,ht,ex⟩ := hx
  obtain ⟨i,z,_,hz,et⟩ := simple_sum sm ht
  obtain ⟨u,v,k,h1,e1⟩ := word_pos L (hz r hr)
  obtain ⟨m,l,j,h2,e2⟩ := word_pos L hs
  exact ⟨u+m,v+l,k+j+i,by omega,by
    rw [Nat.add_mul u m,Nat.add_mul v l,Nat.add_mul (k+j),Nat.add_mul k j]; omega⟩

theorem depth_add (hx : Deep S x) (hy : S.H y) : Deep S (x+y) := by
  obtain ⟨r,s,n,t,hr,hs,ht,ex⟩ := hx
  have := hr.2
  exact ⟨_,_,_,_,⟨S.add hr.1 hy,by omega⟩,hs,ht,by omega⟩

theorem depth_step (hx : Deep S x) (hd : B S d) (i : Nat) : Deep S (x+i*d) := by
  obtain ⟨r,s,n,t,hr,hs,ht,ex⟩ := hx
  exact ⟨_,_,_,_,hr,hs,join ht (repeatStep hd i),by omega⟩

theorem word_depth (ha : M S a) (hb : M S b) (hd : B S d)
    (len : 2 ≤ u+v) (eq : x=u*a+v*b+k*d) : Deep S x := by
  rw [eq]
  apply depth_step _ hd
  have pos : ∀ n y, M S y → 1≤n → M S (n*y) :=
    fun n y hy hn => ⟨multiples hy.1 n,Nat.mul_pos hn hy.2⟩
  by_cases hu : u=0
  · rw [hu,Nat.zero_mul,Nat.zero_add]
    exact ⟨_,_,0,0,pos (v-1) _ hb (by omega),hb,.nil,by
      rw [Nat.add_zero,← Nat.succ_mul,show (v-1).succ=v by omega]⟩
  by_cases hv : v=0
  · rw [hv,Nat.zero_mul,Nat.add_zero]
    exact ⟨_,_,0,0,pos (u-1) _ ha (by omega),ha,.nil,by
      rw [Nat.add_zero,← Nat.succ_mul,show (u-1).succ=u by omega]⟩
  exact ⟨_,_,0,0,pos u _ ha (by omega),pos v _ hb (by omega),.nil,rfl⟩

theorem plus_depth (r : Plus S q a d b p) (sm : Simple S d) :
    Deep S b ∧ ∀ j, (¬Deep S (a+j*d) ∧ a+j*d≠b) ↔ j<a := by
  have ma := ((r.layout a).mpr (.inl ⟨0,by omega,by simp⟩)).1
  have mb := ((r.layout _).mpr (.inr rfl)).1
  have db := word_depth ma mb sm.1 (u:=p) (v:=0) (k:=p*q+1) r.pos
    (by simpa using r.eq : b=p*a+0*b+(p*q+1)*d)
  refine ⟨db,?_⟩
  intro j
  have dp := r.dPos
  have hp := r.pos
  have test : j<a → ¬ Deep S (a+j*d) := by
    intro lt hh
    obtain ⟨u,v,k,len,eq⟩ := depth_word r.layout sm hh
    have ee : 1*a+j*d=(u+v*p)*a+(v*(p*q+1)+k)*d := by
      rw [Nat.one_mul,Nat.add_mul u,Nat.add_mul (v*(p*q+1)),Nat.mul_assoc v p,
        Nat.mul_assoc v (p*q+1),← Nat.add_assoc, Nat.add_assoc (u*a),← Nat.mul_add v,← r.eq]
      omega
    have := normal_le r.co lt ee
    have := Nat.mul_le_mul_left v hp
    rw [Nat.mul_two] at this; omega
  constructor
  · rintro ⟨hn,_⟩
    by_cases h : a≤j
    · have e : a+j*d=(d+1)*a+0*b+(j-a)*d := by
        rw [Nat.zero_mul,Nat.add_zero,Nat.succ_mul,Nat.mul_comm d a,
          show j*d=(j-a)*d+a*d by rw [← Nat.add_mul,Nat.sub_add_cancel h]]
        omega
      exact False.elim (hn (word_depth ma mb sm.1 (by omega) e))
    omega
  intro lt
  exact ⟨test lt,fun h => test lt (by rwa [h])⟩

theorem div_shift (co : Nat.gcd a d=1) (eq : x*d=y*a) : a ∣ x := by
  have := Nat.dvd_gcd (Nat.dvd_mul_left a x)
    (show a ∣ x*d by rw [eq]; exact Nat.dvd_mul_left _ _)
  rwa [Nat.gcd_mul_left,co,Nat.mul_one] at this

theorem minus_b_depth (r : Minus S q a d b n) (sm : Simple S d) :
    Deep S b ↔ d+2≤n := by
  have rel := r.eq
  have pa := r.aPos
  have pb := r.bMem.2
  constructor
  · intro hh
    obtain ⟨u,v,k,len,eq⟩ := depth_word r.layout sm hh
    have vz : v=0 := by
      by_cases pos : 1≤v
      · have h1 := Nat.mul_le_mul_right b pos
        have h2 := Nat.mul_le_mul_left u pa
        rw [Nat.one_mul] at h1
        rw [Nat.mul_one] at h2
        have v1 : v=1 := by
          by_cases h : 1<v
          · have := Nat.mul_lt_mul_of_pos_right h pb
            rw [Nat.one_mul] at this; omega
          omega
        omega
      omega
    rw [vz,Nat.zero_mul] at eq
    have un : u≤n := cancel_le (k:=a) (by omega) pa
    have em : (k+1)*d=(n-u)*a := by
      have := Nat.mul_le_mul_right a un
      rw [sub_times,Nat.succ_mul]; omega
    have hle := Nat.le_of_dvd (show 0<k+1 by omega) (div_shift r.co em)
    have mul := Nat.mul_le_mul_right d hle
    rw [Nat.mul_comm a d,em] at mul
    have := cancel_le mul pa
    omega
  intro le
  have cmp := Nat.mul_le_mul_right a (show d≤n by omega)
  have ee : b=(n-d)*a+0*b+(a-1)*d := by
    rw [Nat.zero_mul,sub_times,sub_times a,Nat.one_mul,Nat.mul_comm a d]
    have := Nat.mul_le_mul_right d pa
    rw [Nat.one_mul,Nat.mul_comm a d] at this
    omega
  exact word_depth r.aMem r.bMem sm.1 (by omega) ee

theorem too_early (r : Minus S q a d b n)
    (len : 2 ≤ u+v*n) (eq : a+j*d=u*a+v*b+k*d) :
    a-(d+1)/n ≤ j := by
  have pa := r.aPos
  have rel := r.eq
  have mul := Nat.mul_le_mul_right a len
  rw [Nat.two_mul] at mul
  have ev : v*b+v*d=v*n*a := by rw [← Nat.mul_add,rel,Nat.mul_assoc]
  have h : a+(j+v)*d=(u+v*n)*a+k*d := by
    rw [Nat.add_mul j,Nat.add_mul u]; omega
  have lt : k<j+v := Nat.lt_of_mul_lt_mul_right (by omega : k*d<(j+v)*d)
  have e : (j+v-k)*d=(u+v*n-1)*a := by
    rw [sub_times,sub_times (u+v*n),Nat.one_mul]; omega
  obtain ⟨c,hc⟩ := div_shift r.co e
  have pc : 1≤c := by
    by_cases h0 : c=0
    · rw [h0,Nat.mul_zero] at hc; omega
    omega
  have ec : c*d=u+v*n-1 := by
    rw [hc,Nat.mul_comm a c,Nat.mul_assoc c,Nat.mul_comm a d,← Nat.mul_assoc] at e
    exact Nat.eq_of_mul_eq_mul_right pa e
  have cb : b ≤ c*b := by
    have := Nat.mul_le_mul_right b pc
    rwa [Nat.one_mul] at this
  have ecb : c*b+c*d=(a*c)*n := by
    rw [← Nat.mul_add,rel,Nat.mul_comm a c,Nat.mul_assoc,Nat.mul_comm a n]
  have imp := Nat.mul_le_mul_right n (show a*c ≤ j+v by omega)
  rw [Nat.add_mul j] at imp
  have hb : a*n ≤ j*n+d+1 := by rw [Nat.mul_comm a n]; omega
  have hf : a-j ≤ (d+1)/n := by
    rw [Nat.le_div_iff_mul_le r.pos,sub_times]
    omega
  omega

theorem minus_depth (r : Minus S q a d b n) (sm : Simple S d)
    (hn : 2≤n) (hb : 1<b) :
    (¬Deep S (a+j*d) ∧ a+j*d≠b) ↔ j<a-(d+1)/n := by
  let v := (d+1)/n
  have dp := r.dPos
  have rel := r.eq
  have bound : v*n ≤ d+1 := (Nat.le_div_iff_mul_le r.pos).mp (Nat.le_refl _)
  have va : v<a := Nat.lt_of_mul_lt_mul_right
    (show v*n<a*n by rw [Nat.mul_comm a n]; omega)
  constructor
  · rintro ⟨nd,ne⟩
    change j<a-v
    by_cases h : a-v≤j
    · let u := d+1-v*n
      let k := j-(a-v)
      have eu : u*a+v*n*a=d*a+a := by
        rw [← Nat.add_mul,show u+v*n=d+1 by unfold u; omega,Nat.succ_mul]
      have ev : v*b+v*d=v*n*a := by rw [← Nat.mul_add,rel,Nat.mul_assoc]
      have ek : j*d+v*d=k*d+d*a := by
        rw [← Nat.add_mul,Nat.mul_comm d a,← Nat.add_mul,show j+v=k+a by unfold k; omega]
      have eq : a+j*d=u*a+v*b+k*d := by omega
      by_cases len : 2≤u+v
      · exact False.elim (nd (word_depth r.aMem r.bMem sm.1 len eq))
      have vz : v=1 := by
        by_cases h0 : v=0
        · have hu : u=d+1 := by unfold u; rw [h0,Nat.zero_mul]; omega
          omega
        have hv : 1 ≤ v := Nat.pos_of_ne_zero h0
        exact Nat.le_antisymm (Nat.le_trans (Nat.le_add_left v u) (Nat.le_of_lt_succ (Nat.lt_of_not_ge len))) hv
      have uz : u=0 := by omega
      rw [vz,uz,Nat.zero_mul,Nat.one_mul,Nat.zero_add] at eq
      by_cases kz : k=0
      · rw [kz,Nat.zero_mul,Nat.add_zero] at eq; exact False.elim (ne eq)
      let m := k-1
      have en : k*d=m*d+d := by rw [← Nat.succ_mul,show m.succ=k by unfold m; omega]
      have e' : a+j*d=n*a+0*b+m*d := by rw [Nat.zero_mul]; omega
      exact False.elim (nd (word_depth r.aMem r.bMem sm.1 (by omega) e'))
    omega
  intro lt
  constructor
  · intro deep
    obtain ⟨u,v,k,len,eq⟩ := depth_word r.layout sm deep
    have := Nat.mul_le_mul_left v hn
    rw [Nat.mul_two] at this
    exact Nat.not_le_of_gt lt (too_early r (by omega) eq)
  intro eq
  exact Nat.not_le_of_gt lt (too_early r (u:=0) (v:=1) (k:=0)
    (by simp; exact hn) (by simpa using eq))

end TraceIndex
