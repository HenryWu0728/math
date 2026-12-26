module

public import MSW.Descent
public import MSW.FiniteParity

@[expose] public section
noncomputable section
namespace MSW
open ValuativeRel IsLocalRing
open scoped NNReal
variable {a b c : ℕ}

def LocalUniqueness (a b c : ℕ) : Prop :=
  ∀ {R k : Type} [CommRing R] [IsDomain R] [Field k] (D : Place R k)
    [CharP k 2] [PerfectRing k 2] [CharZero R] {F : Type} [Field F]
    (f : R →+* F), Function.Injective f → ∀ x y X Y : R,
    D.rd x ≠ 0 → D.rd y ≠ 0 → D.rd X ≠ 0 → D.rd Y ≠ 0 →
    Exceptional a b c (f x) (f y) → Exceptional a b c (f X) (f Y) →
    values (b-a) (f x) (f y) = values (b-a) (f X) (f Y)

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [ProperSpace K]

theorem local_field (h : LocalUniqueness a b c) (h2 : ‖(2:K)‖₊ < 1)
    {x y X Y : K} (hx : ‖x‖₊ = 1) (hy : ‖y‖₊ = 1) (hX : ‖X‖₊ = 1) (hY : ‖Y‖₊ = 1)
    (p : Exceptional a b c x y) (q : Exceptional a b c X Y) :
    values (b-a) x y = values (b-a) X Y := by
  let : Valued K ℝ≥0 := NormedField.toValued
  let : ValuativeRel K := .ofValuation (Valued.v (R:=K) (Γ₀:=ℝ≥0))
  let v := (Valued.v (R:=K) (Γ₀:=ℝ≥0))
  have : v.Compatible := .ofValuation v
  have hv := isEquiv (valuation K) v
  have hlt : valuation K 2 < 1 := hv.lt_one_iff_lt_one.mpr h2
  have : ValuativeRel.IsNontrivial K :=
    ⟨⟨valuation K 2,by simp,hlt.ne⟩⟩
  have : IsValuativeTopology K :=
    .of_mem_nhds_zero_iff_vle v (fun {_} ↦ Valued.mem_nhds_zero)
  have : IsNonarchimedeanLocalField K := ⟨⟩
  have : CharP (ResidueField 𝒪[K]) 2 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    rw [← map_natCast (residue 𝒪[K]),residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff K (valuation K)).mpr
    change valuation K ((valuation K).valuationSubring.subtype (2:𝒪[K])) < 1
    rw [map_ofNat]; exact hlt
  have : PerfectRing (ResidueField 𝒪[K]) 2 := by infer_instance
  obtain ⟨D,rd⟩ := dvrPlace 𝒪[K]
  let f : 𝒪[K] →+* K := (valuation K).valuationSubring.subtype
  let u (z : K) (e : ‖z‖₊ = 1) : 𝒪[K] := ⟨z,hv.le_one_iff_le_one.mpr e.le⟩
  have nz (z : K) (e : ‖z‖₊ = 1) : D.rd (u z e) ≠ 0 := by
    rw [rd,Ne,residue_eq_zero_iff]
    intro hm
    have hl := (Valuation.mem_maximalIdeal_iff K (valuation K)).mp hm
    exact e.not_lt (hv.lt_one_iff_lt_one.mp hl)
  exact h D f Subtype.val_injective _ _ _ _ (nz _ hx) (nz _ hy) (nz _ hX) (nz _ hY) p q

theorem Exceptional.of_map {E F : Type*} [Field E] [Field F] (g : E →+* F) {x y : E}
    (p : Exceptional a b c (g x) (g y)) : Exceptional a b c x y := by
  have fix (n : ℕ) (e : S (g x) (g y) n = 0) : S x y n = 0 := by
    apply g.injective
    simpa [S] using e
  refine ⟨⟨by intro e; exact p.hx (by rw [e,map_zero]),
    by intro e; exact p.hy (by rw [e,map_zero]),fix _ p.za,fix _ p.zb,fix _ p.zc⟩,?_⟩
  rintro ⟨n,hn,hx,hy⟩
  exact p.nt ⟨n,hn,by rw [← map_pow,hx,map_one],by rw [← map_pow,hy,map_one]⟩

def UnitsAtTwo (a b c : ℕ) : Prop :=
  ∀ {x y : PadicAlgCl 2}, Exceptional a b c x y → Normal x y → ‖x‖ = 1

theorem at_two (h : LocalUniqueness a b c) (units : UnitsAtTwo a b c) :
    UniqueAtTwo a b c := by
  intro x y u v p np q nq
  let L := IntermediateField.adjoin ℚ_[2] ({x,y,u,v} : Set (PadicAlgCl 2))
  have : FiniteDimensional ℚ_[2] L := IntermediateField.finiteDimensional_adjoin
    (fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let : NormedSpace ℚ_[2] L := ⟨fun s z ↦ norm_smul_le s (z : PadicAlgCl 2)⟩
  have : ProperSpace L := FiniteDimensional.proper ℚ_[2] L
  let X : L := ⟨x,IntermediateField.subset_adjoin _ _ (by simp)⟩
  let Y : L := ⟨y,IntermediateField.subset_adjoin _ _ (by simp)⟩
  let U : L := ⟨u,IntermediateField.subset_adjoin _ _ (by simp)⟩
  let V : L := ⟨v,IntermediateField.subset_adjoin _ _ (by simp)⟩
  have h2 : ‖(2:L)‖₊ < 1 := by
    change ‖L.val (2:L)‖₊ < 1
    rw [map_ofNat]
    have hv := PadicAlgCl.valuation_p 2
    norm_num at hv
    rw [hv]; norm_num
  have ex := Exceptional.of_map L.val.toRingHom (x:=X) (y:=Y) p
  have eu := Exceptional.of_map L.val.toRingHom (x:=U) (y:=V) q
  have he := local_field h h2 (x:=X) (y:=Y) (X:=U) (Y:=V)
    (NNReal.eq (units p np)) (NNReal.eq (units p.swap ⟨np.2,np.1⟩))
    (NNReal.eq (units q nq)) (NNReal.eq (units q.swap ⟨nq.2,nq.1⟩)) ex eu
  simp only [values,Prod.mk.injEq] at he ⊢
  exact ⟨congrArg Subtype.val he.1,congrArg Subtype.val he.2.1,
    congrArg Subtype.val he.2.2.1,congrArg Subtype.val he.2.2.2⟩

theorem odd_units (d : CKW.Degrees a b c) (ha : Odd a) (hb : Odd b) :
    UnitsAtTwo a b c := by
  intro x y p np
  refine np.1.eq_or_lt.resolve_right (fun lt ↦ ?_)
  have dv := (Finite.oddPair p.hx lt d.ap d.ab ha hb p.za p.zb).1
  rw [Nat.odd_iff] at hb
  omega

end MSW
