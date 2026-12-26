module

public import MSW.DoubleG

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {L M U V z Z T x y : R} {a b r s : k} {i d m n t : ℕ}

lemma compare {a b c d e f : k} (v : R) (rv : D.rd v=0) (nv : D.tr D.e v≠0)
    (h : D.C a*D.tr D.e z + D.C b*D.tr D.e v=D.C c)
    (g : D.C d*D.tr D.e z + D.C e*D.tr D.e v=D.C f) :
    a*f=d*c ∧ a*e=d*b := by
  have he : D.C (a*f-d*c)+D.C (d*b-a*e)*D.tr D.e v=0 := by
    simp only [map_sub,map_mul]
    linear_combination D.C d*h-D.C a*g
  obtain ⟨hc,hd⟩ := independent D rv nv he
  exact ⟨sub_eq_zero.mp hc,(sub_eq_zero.mp hd).symm⟩

lemma makeJet (te : t+t=D.e) (l : D.Lo (delta D L) t)
    (hu : D.Unram U) (ru : D.rd U=D.rd L) :
    D.Lo (L-U) t ∧ ∃ z, Jet D L U z := by
  have he : D.Lo (L-U) t := by
    have h := modTwo D hu.two
    rw [ru] at h
    apply (l.sub (h.down (show t ≤ D.e by omega))).as_eq
    unfold delta;ring
  obtain ⟨z,hz⟩ := D.at_two.dvd ((he.pow 2).down (by omega))
  exact ⟨he,z,hu,ru,hz⟩

variable [CharZero R]

lemma repeatFinish (hm : Odd m) (zm : S x y m=0)
    (hd : Odd d) (hn : Odd n) (lt : d<n)
    (lv : Level D x y T Z m i L M) (ea : a=(D.rd x^m)^(2^i)) (eb : b=(D.rd y^m)^(2^i))
    (ha : a≠0) (hb : b≠0) (ab : a+b=1) (hr : r≠0) (hs : s≠0)
    (rs : r+s=1) (nc : 1+r*s≠0) (ax : D.rd L*a^2=D.rd M*b^2)
    (row : D.Lo (D.lf r*delta D L+D.lf s*delta D M) D.e)
    (te : t+t=D.e) (ll : D.Lo (delta D L) t) (lm : D.Lo (delta D M) t)
    (ne : ¬ (D.Lo (delta D L) (t+1) ∧ D.Lo (delta D M) (t+1)))
    (fd : 1 + D.lf r*(1+2*L)^d+D.lf s*(1+2*M)^d=0)
    (fn : 1 + D.lf r*(1+2*L)^n+D.lf s*(1+2*M)^n=0) : False := by
  have line := D.odd_digit_eq rs hd fd
  obtain ⟨p,q,rfl,rfl,pq⟩ := odd_roots rs
  rw [map_pow,map_pow] at fd fn
  obtain ⟨hk,hf,c,cc,hc,hK⟩ :=
    repeatData D (A:=D.lf p) (B:=D.lf q) hd hn lt fd fn
  have rep : p^2*H (D.rd L)+q^2*H (D.rd M)=0 := by
    simpa only [oddK,H,map_add,map_mul,map_pow,map_one,map_ofNat,rd_lf,CharTwo.two_eq_zero,
      zero_mul,add_zero,one_mul] using hk
  obtain ⟨hp,hq,eq⟩ := field_reduce ab rs ha hb hr hs nc ax line rep
  have pa : p=a^4 := by apply (frobenius k 2).injective;exact hp.trans (pow_mul a 4 2)
  have qb : q=b^4 := by apply (frobenius k 2).injective;exact hq.trans (pow_mul b 4 2)
  rw [←pa,←qb] at eq
  obtain ⟨U,V,hu,hv,ru,rv,he,hk0⟩ := refPoint D pq (by rw [pa];exact pow_ne_zero _ ha)
    (by rw [qb];exact pow_ne_zero _ hb) eq line
  obtain ⟨u,z,f⟩ := makeJet D te ll hu ru
  obtain ⟨v,z',g⟩ := makeJet D te lm hv rv
  have hxy := D.at_two.dvd ((u.mul v).down te.ge)
  let w := p^2/q^2
  have hw : q^2*w=p^2 := by unfold w;exact mul_div_cancel₀ _ hs
  have hF := repeatedF D f g hs hw row hc hf hK he hk0
  obtain ⟨P,rp,h₁,h₂⟩ := halfData D hm zm lv ea eb
  have hG := repeatedG D f g hs hw row hxy rp h₁ h₂
  have nz := f.ramified D g hs hw row te ne
  obtain ⟨valEq,derEq⟩ := compare D (L-U) (by simp [ru]) nz hF hG
  exact field_finish ab rs ha hb hr hs nc hw cc ax line rep valEq derEq

lemma repeated (hm : Odd m) (hd : Odd d) (hn : Odd n) (lt : d<n)
    (hx : D.rd x≠0) (hy : D.rd y≠0) (zm : S x y m=0)
    (zd : S x y (2^(i+1)*d)=0) (zn : S x y (2^(i+1)*n)=0)
    (_ht : 0<t) (ex : D.Ex (x-D.lf (D.rd x)) t)
    (nc : 1+D.rd x^(2^(i+1)*d)*D.rd y^(2^(i+1)*d)≠0)
    (H : Contact D x y m d i t 1 Z) : False := by
  have hz := H.eq
  have he := H.depth
  rw [mul_one] at hz he
  obtain ⟨L,M,lv⟩ := level D hm hx hy zm hz
  have te : t*2^i+t*2^i=D.e := by rw [pow_succ,← mul_assoc] at he;omega
  have fd := lv.eval D zd
  have fn := lv.eval D zn
  have row := line D (D.odd_sum zd) hd fd
  have row' := line D (D.odd_sum zn) hn fn
  have et := D.odd_ex hm hx ex
  obtain ⟨ll,lm,ne,u⟩ := lv.equalRows D hx hy (D.odd_sum zm) (et.pow _) te H.low (D.odd_sum zd) row
  have ep := D.ep
  obtain ⟨rx,ry⟩ := u _ _ (D.odd_sum zn) (row'.down (by omega))
  rw [←rx,←ry] at fn
  have ax := lv.left0.trans lv.right0.symm
  rw [pow_succ,pow_mul,pow_mul] at ax
  exact repeatFinish D hm zm hd hn lt lv rfl rfl (pow_ne_zero _ (pow_ne_zero _ hx))
    (pow_ne_zero _ (pow_ne_zero _ hy)) (Window.frob_one (D.odd_sum zm) i) (pow_ne_zero _ hx)
    (pow_ne_zero _ hy) (D.odd_sum zd) nc ax row te ll lm ne fd fn

end MSW.Place.Double
