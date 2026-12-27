module

public import MSW.ZDoubleFG

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZDouble
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {L M U V z Z T x y : R} {a b r s : k} {d m n : ℤ} {i t : ℕ}

open Double (delta field_reduce refPoint makeJet repeatedF repeatedG compare field_finish)

variable [CharZero R]

lemma repeatFinish (hm : Odd m) (zm : ZS x y m=0)
    (hd : Odd d) (hn : Odd n) (lt : d<n)
    (lv : Level D x y T Z m i L M) (ea : a=(D.rd x^m)^(2^i)) (eb : b=(D.rd y^m)^(2^i))
    (ha : a≠0) (hb : b≠0) (ab : a+b=1) (hr : r≠0) (hs : s≠0)
    (rs : r+s=1) (nc : 1+r*s≠0) (ax : D.rd L*a^2=D.rd M*b^2)
    (row : D.Lo (D.lf r*delta D L+D.lf s*delta D M) D.e)
    (te : t+t=D.e) (ll : D.Lo (delta D L) t) (lm : D.Lo (delta D M) t)
    (ne : ¬ (D.Lo (delta D L) (t+1) ∧ D.Lo (delta D M) (t+1)))
    (fd : 1 + D.lf r*(1+2*L)^d+D.lf s*(1+2*M)^d=0)
    (fn : 1 + D.lf r*(1+2*L)^n+D.lf s*(1+2*M)^n=0) : False := by
  have line := D.zodd_digit_eq rs hd fd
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
    (hx : D.rd x≠0) (hy : D.rd y≠0) (zm : ZS x y m=0)
    (zd : ZS x y (2^(i+1)*d)=0) (zn : ZS x y (2^(i+1)*n)=0)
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
  have row := line D (D.zsum zd) hd fd
  have row' := line D (D.zsum zn) hn fn
  have et := D.zodd_ex hm hx ex
  obtain ⟨ll,lm,ne,u⟩ := lv.equalRows D hx hy (D.zsum zm) (et.pow _) te H.low (D.zsum zd) row
  have ep := D.ep
  obtain ⟨rx,ry⟩ := u _ _ (D.zsum zn) (row'.down (by omega))
  rw [←rx,←ry] at fn
  have ax := lv.left0.trans lv.right0.symm
  rw [pow_succ,pow_mul,pow_mul] at ax
  exact repeatFinish D hm zm hd hn lt lv rfl rfl (pow_ne_zero _ (zpow_ne_zero _ hx))
    (pow_ne_zero _ (zpow_ne_zero _ hy)) (Window.frob_one (D.zsum zm) i) (zpow_ne_zero _ hx)
    (zpow_ne_zero _ hy) (D.zsum zd) nc ax row te ll lm ne fd fn

end MSW.Place.ZDouble
