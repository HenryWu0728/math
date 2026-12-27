module

public import MSW.ZDoubleMixed

@[expose] public section
noncomputable section
open scoped MSW.Signed
namespace MSW.Place.ZDouble
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (D : Place R k) [CharP k 2] [PerfectRing k 2]
open Double (modTwo)
section
variable {A B L M U V z z' : R} {a b r s l m w : k} {d n : ℤ}

omit [PerfectRing k 2] in
lemma repeatData [CharZero R] (hd : Odd d) (hn : Odd n) (lt : d < n)
    (zd : zoddF A B L M d=0) (zn : zoddF A B L M n=0) :
    D.rd (oddK A B L M)=0 ∧ (8:R) ∣ oddF A B L M 1 ∧
    ∃ c : R, (D.rd c=0 ∨ D.rd c=1) ∧
      ((2:R) ∣ c ∨ (2:R) ∣ c-1) ∧ (4:R) ∣ oddK A B L M - 2*c*oddJ A B L M := by
  obtain ⟨hk,hf⟩ := D.zodd_repeat_expansion A B L M hd hn lt zd zn
  obtain ⟨s,t,he⟩ := hf 1 (by decide)
  change oddF A B L M 1 = _ at he
  refine ⟨hk,⟨s*oddJ A B L M+4*t, by linear_combination he⟩,?_⟩
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := hn
  let r := j-i
  have hr : (r:R)≠0 := Int.cast_ne_zero.mpr (by unfold r;omega)
  obtain ⟨u,hu⟩ := D.zodd_difference A B L M i r
  rw [← show n=2*i+1+2*r by unfold r;omega,←hi,zd,zn,sub_self] at hu
  have ee := (mul_eq_zero.mp hu.symm).resolve_left (mul_ne_zero (by norm_num) hr)
  let c := -(2*(i:R)+r-1)
  have hv : (2:R) ∣ c ∨ (2:R) ∣ c-1 := by
    rcases Int.even_or_odd r with ⟨v,hv⟩|⟨v,hv⟩
    · right; exact ⟨-i-(v:R),by unfold c; rw [hv]; push_cast;ring⟩
    · left; exact ⟨-i-(v:R),by unfold c; rw [hv]; push_cast;ring⟩
  refine ⟨c,?_,hv,⟨-2*u,by unfold c;linear_combination ee⟩⟩
  rcases hv with h|h
  · exact .inl ((modTwo D h).red D.ep)
  · exact .inr (by simpa [sub_eq_zero] using (modTwo D h).red D.ep)

end

variable {A B L M U V z z' T Z P x y : R} {a b r s w : k} {m : ℤ} {i t : ℕ}

omit [PerfectRing k 2] in
lemma halfData (hm : Odd m) (zm : ZS x y m=0) (lv : Level D x y T Z m i L M)
    (ea : a=(D.rd x^m)^(2^i)) (eb : b=(D.rd y^m)^(2^i)) :
    ∃ P, D.rd P=a*b ∧
      (4:R) ∣ P^2 - D.lf (a*b)^2*(1+2*(L+M)) ∧
      (4:R) ∣ 1 - D.lf a^2 - D.lf b^2 - 2*(P+D.lf a^2*L+D.lf b^2*M) := by
  let X := (x^m)^(2^i)
  let Y := (y^m)^(2^i)
  have hx : X^2=D.lf a^2*(1+2*L)^m := by
    unfold X
    rw [← pow_mul,← pow_succ,zp_comm,lv.left,zp_mul,← D.lf_zp,
      ← ZCyclo.field_comm (D.rd x),pow_succ 2 i,pow_mul _ (2^i),←ea,map_pow]
  have hy : Y^2=D.lf b^2*(1+2*M)^m := by
    unfold Y
    rw [← pow_mul,← pow_succ,zp_comm,lv.right,zp_mul,← D.lf_zp,
      ← ZCyclo.field_comm (D.rd y),pow_succ 2 i,pow_mul _ (2^i),←eb,map_pow]
  have he : (2:R) ∣ 1+X+Y := by
    apply D.at_two.dvd
    apply D.vanish.mp
    have h := congrArg (D.tr D.e) (congrArg (fun r:R => r^(2^i)) zm)
    simpa only [ZS,X,Y,map_add,map_one,map_pow,add_pow_expChar_pow,one_pow,
      zero_pow (by positivity : 2^i≠(0:ℕ)),map_zero] using h
  obtain ⟨v,hv⟩ := he
  obtain ⟨u,hu⟩ := D.zodd_principal_pow hm L
  obtain ⟨p,hp⟩ := D.zodd_principal_pow hm M
  rw [hu] at hx
  rw [hp] at hy
  refine ⟨X*Y,by simp only [X,Y,map_mul,map_pow,D.rd_zp,ea,eb],?_,?_⟩
  · rw [mul_pow,hx,hy,map_mul]
    refine ⟨(D.lf a*D.lf b)^2*(L*M+u+p+2*L*p+2*M*u+4*u*p),?_⟩
    ring
  · refine ⟨v-v^2+D.lf a^2*u+D.lf b^2*p,?_⟩
    linear_combination hx+hy+(1-X-Y-2*v)*hv

end MSW.Place.ZDouble
