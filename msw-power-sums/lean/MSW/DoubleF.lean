module

public import MSW.DoubleJet

@[expose] public section
noncomputable section
namespace MSW.Place.Double
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
variable {A B L M U V z z' : R} {a b r s l m w : k} {d n : ℕ}

omit [PerfectRing k 2] in
lemma repeatData [CharZero R] (hd : Odd d) (hn : Odd n) (lt : d < n)
    (zd : oddF A B L M d=0) (zn : oddF A B L M n=0) :
    D.rd (oddK A B L M)=0 ∧ (8:R) ∣ oddF A B L M 1 ∧
    ∃ c : R, (D.rd c=0 ∨ D.rd c=1) ∧
      ((2:R) ∣ c ∨ (2:R) ∣ c-1) ∧ (4:R) ∣ oddK A B L M - 2*c*oddJ A B L M := by
  obtain ⟨hk,hf⟩ := D.odd_repeat_expansion A B L M hd hn lt zd zn
  obtain ⟨s,t,he⟩ := hf 1 (by decide)
  refine ⟨hk,⟨s*oddJ A B L M+4*t, by linear_combination he⟩,?_⟩
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := hn
  let r := j-i
  have hr : (r:R)≠0 := Nat.cast_ne_zero.mpr (by unfold r;omega)
  obtain ⟨u,hu⟩ := D.odd_difference A B L M i r
  rw [← show n=2*i+1+2*r by unfold r;omega,←hi,zd,zn,sub_self] at hu
  have ee := (mul_eq_zero.mp hu.symm).resolve_left (mul_ne_zero (by norm_num) hr)
  let c := -(2*(i:R)+r-1)
  have hv : (2:R) ∣ c ∨ (2:R) ∣ c-1 := by
    rcases Nat.even_or_odd r with ⟨v,hv⟩|⟨v,hv⟩
    · right; exact ⟨-i-(v:R),by unfold c; rw [hv]; push_cast;ring⟩
    · left; exact ⟨-i-(v:R),by unfold c; rw [hv]; push_cast;ring⟩
  refine ⟨c,?_,hv,⟨-2*u,by unfold c;linear_combination ee⟩⟩
  rcases hv with h|h
  · exact .inl ((modTwo D h).red D.ep)
  · exact .inr (by simpa [sub_eq_zero] using (modTwo D h).red D.ep)

private lemma constantParity {c : R} (h : (2:R) ∣ c ∨ (2:R) ∣ c-1) :
    D.tr D.e c = D.C (D.rd c) := by
  rcases h with h|h
  · rw [(modTwo D h).vanish,(modTwo D h).red D.ep,map_zero]
  · have e : D.rd c=1 := by simpa [sub_eq_zero] using (modTwo D h).red D.ep
    rw [(modTwo D h).eq,e,map_one,map_one]

lemma repeatedF {c : R} (f : Jet D L U z) (g : Jet D M V z')
    (hs : b^2≠0) (hw : b^2*w=a^2)
    (row : D.Lo (D.lf (a^2) * delta D L+D.lf (b^2) * delta D M) D.e)
    (hc : (2:R) ∣ c ∨ (2:R) ∣ c-1)
    (hf : (8:R) ∣ oddF (D.lf a) (D.lf b) L M 1)
    (hk : (4:R) ∣ oddK (D.lf a) (D.lf b) L M - 2*c*oddJ (D.lf a) (D.lf b) L M)
    (e : 1+(D.lf a)^2*(1+2*U)+(D.lf b)^2*(1+2*V)=0)
    (k0 : (4:R) ∣ oddK (D.lf a) (D.lf b) U V) :
    D.C (a^2+b^2*w^2)*D.tr D.e z +
      D.C (a^2*(H (D.rd L)+H (D.rd M)))*D.tr D.e (L-U) =
        D.C (D.rd c*(a^2*H (D.rd L)^2+b^2*H (D.rd M)^2)) := by
  obtain ⟨l,hl⟩ := f.offset D
  obtain ⟨m,hm⟩ := g.offset D
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hk
  obtain ⟨t,ht⟩ := k0
  have hp' : D.lf a^2*(L-U)+D.lf b^2*(M-V)=4*p := by
    apply mul_left_cancel₀ D.at_two.ne
    simp only [oddF,pow_one] at hp
    linear_combination hp-e
  have h : D.tr D.e (D.lf a^2*(z+H U*(L-U))+D.lf b^2*(z'+H V*(M-V))-
      c*oddJ (D.lf a) (D.lf b) L M)=0 := by
    apply cancelFour
    refine ⟨q-t-p-D.lf a^2*l-D.lf b^2*m,?_⟩
    unfold oddK at ht hq
    linear_combination hq-ht - hp' - (D.lf a)^2*hl - (D.lf b)^2*hm
  have hu : D.Unram (H U) := f.un.add (f.un.pow 2)
  have hv : D.Unram (H V) := g.un.add (g.un.pow 2)
  obtain ⟨hmv,hz⟩ := f.compare D g hs hw row
  have htJ : D.tr D.e (oddJ (D.lf a) (D.lf b) L M)=
      D.C a^2*D.C (H (D.rd L)^2)+D.C b^2*D.C (H (D.rd M)^2) := by
    rw [oddJ,map_add,map_mul,map_mul _ (D.lf b^2),f.joint D,g.joint D,map_pow,map_pow];rfl
  rw [map_sub,map_mul _ c,constantParity D hc,htJ,sub_eq_zero] at h
  have hu' : D.tr D.e (H U)=D.C (H (D.rd L)) := by rw [constant D hu];simp [H,f.res]
  have hv' : D.tr D.e (H V)=D.C (H (D.rd M)) := by rw [constant D hv];simp [H,g.res]
  simp only [map_add,map_mul,map_pow,D.to_co le_rfl,hu',hv',hmv,hz] at h
  have wc := congrArg D.C hw
  simp only [map_add,map_mul,map_pow,C] at wc h ⊢
  linear_combination h - (D.co (le_refl D.e) (H (D.rd M))) * D.tr D.e (L-U) * wc

end MSW.Place.Double
