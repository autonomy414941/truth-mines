module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TruthMines.EuclideanNumberFields.MotzkinFiltration

/-!
# Universe Transfer and Ring-Isomorphism Invariance for Number Fields

Because analytic modules in `TruthMines.Core.NumberTheory` (such as
`ExtendedRiemannHypothesis.dedekindZeta_criticalLine`) are formulated at `Type 0`, whereas the
headline theorems in `TruthMines.EuclideanNumberFields.Main` quantify universe-polymorphically over
`(K : Type*) [Field K] [NumberField K]`, this module constructs for any number field `K : Type u` an
isomorphic `ℚ`-algebra number field `K₀ : Type 0` (`AdjoinRoot (minpoly ℚ pb.gen)`) and proves
that all Euclidean, PID, unit-group, discriminant, and prime-ideal unit-surjectivity predicates are
invariant under `K ≃ₐ[ℚ] K₀`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EuclideanNumberFields

open NumberField IsDedekindDomain Polynomial

/-- Forward transport of `IsEuclideanDomain` across a ring isomorphism. -/
lemma isEuclideanDomain_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (g : R ≃+* S) (hR : IsEuclideanDomain R) :
    IsEuclideanDomain S := by
  rcases hR with ⟨hdomR, φ, hdiv⟩
  let _ : IsDomain R := hdomR
  have hdomS : IsDomain S := g.symm.injective.isDomain g.symm.toRingHom
  refine ⟨hdomS, fun y => φ (g.symm y), fun a b hb => ?_⟩
  have hb' : g.symm b ≠ 0 := by
    intro h0
    exact hb (by simpa using congrArg g h0)
  obtain ⟨q, r, heq, hr⟩ := hdiv (g.symm a) (g.symm b) hb'
  refine ⟨g q, g r, ?_, ?_⟩
  · calc
      a = g (g.symm a) := (g.apply_symm_apply a).symm
      _ = g (g.symm b * q + r) := by rw [heq]
      _ = b * g q + g r := by simp [map_add, map_mul]
  · rcases hr with rfl | hlt
    · exact Or.inl (map_zero g)
    · exact Or.inr (by simpa using hlt)

/-- `IsEuclideanDomain` is invariant under ring isomorphism. -/
theorem isEuclideanDomain_iff_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) :
    IsEuclideanDomain R ↔ IsEuclideanDomain S :=
  ⟨isEuclideanDomain_of_ringEquiv f, isEuclideanDomain_of_ringEquiv f.symm⟩

/-- Forward transport of `IsPrincipalIdealRing` across a ring isomorphism. -/
lemma isPrincipalIdealRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (g : R ≃+* S) (hR : IsPrincipalIdealRing R) :
    IsPrincipalIdealRing S := by
  refine ⟨fun I => ?_⟩
  obtain ⟨a, ha⟩ := hR.principal (I.comap g.toRingHom)
  refine ⟨g a, ?_⟩
  ext x
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hx
    have hx' : g.symm x ∈ I.comap g.toRingHom := by
      change g (g.symm x) ∈ I
      simpa using hx
    rw [ha, Ideal.mem_span_singleton] at hx'
    rcases hx' with ⟨c, hc⟩
    refine ⟨g c, ?_⟩
    calc
      x = g (g.symm x) := (g.apply_symm_apply x).symm
      _ = g (a * c) := by rw [hc]
      _ = g a * g c := map_mul g a c
  · rintro ⟨c, rfl⟩
    have ha_mem : g a ∈ I := by
      have : a ∈ I.comap g.toRingHom := by
        rw [ha, Ideal.mem_span_singleton]
      exact this
    exact I.mul_mem_right c ha_mem

/-- `IsPrincipalIdealRing` is invariant under ring isomorphism. -/
theorem isPrincipalIdealRing_iff_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) :
    IsPrincipalIdealRing R ↔ IsPrincipalIdealRing S :=
  ⟨isPrincipalIdealRing_of_ringEquiv f, isPrincipalIdealRing_of_ringEquiv f.symm⟩

/-- Infinitude of the unit group is invariant under ring isomorphism. -/
theorem infinite_units_iff_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) :
    Infinite Rˣ ↔ Infinite Sˣ :=
  (Units.mapEquiv f.toMulEquiv).toEquiv.infinite_iff

/-- Pushforward of height-one prime ideals along a ring isomorphism `f : R ≃+* S`, defined via
preimage under `f.symm`. -/
def heightOneSpectrumEquivOfRingEquiv {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] (f : R ≃+* S) :
    HeightOneSpectrum R ≃ HeightOneSpectrum S where
  toFun 𝔭 :=
    { asIdeal := Ideal.comap f.symm.toRingHom 𝔭.asIdeal
      isPrime := Ideal.comap_isPrime f.symm.toRingHom 𝔭.asIdeal
      ne_bot := by
        intro hbot
        apply 𝔭.ne_bot
        ext x
        simp only [Submodule.mem_bot]
        constructor
        · intro hx
          have hfx : f x ∈ Ideal.comap f.symm.toRingHom 𝔭.asIdeal := by
            change f.symm (f x) ∈ 𝔭.asIdeal
            simpa using hx
          rw [hbot, Submodule.mem_bot] at hfx
          exact f.injective (by simpa using hfx)
        · rintro rfl
          exact zero_mem _ }
  invFun 𝔮 :=
    { asIdeal := Ideal.comap f.toRingHom 𝔮.asIdeal
      isPrime := Ideal.comap_isPrime f.toRingHom 𝔮.asIdeal
      ne_bot := by
        intro hbot
        apply 𝔮.ne_bot
        ext y
        simp only [Submodule.mem_bot]
        constructor
        · intro hy
          have hfy : f.symm y ∈ Ideal.comap f.toRingHom 𝔮.asIdeal := by
            change f (f.symm y) ∈ 𝔮.asIdeal
            simpa using hy
          rw [hbot, Submodule.mem_bot] at hfy
          exact f.symm.injective (by simpa using hfy)
        · rintro rfl
          exact zero_mem _ }
  left_inv 𝔭 := by
    ext x
    change f.symm (f x) ∈ 𝔭.asIdeal ↔ x ∈ 𝔭.asIdeal
    simp
  right_inv 𝔮 := by
    ext y
    change f (f.symm y) ∈ 𝔮.asIdeal ↔ y ∈ 𝔮.asIdeal
    simp

/-- Ring isomorphism `f : R ≃+* S` induces `R ⧸ I ≃+* S ⧸ I.comap f.symm`. -/
def quotientRingEquivOfComapSymm {R S : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) (I : Ideal R) :
    (R ⧸ I) ≃+* (S ⧸ Ideal.comap f.symm.toRingHom I) where
  __ := Ideal.quotientMap (Ideal.comap f.symm.toRingHom I) f.toRingHom (fun x hx => by
    change f.symm (f x) ∈ I
    simpa using hx)
  invFun := Ideal.quotientMap I f.symm.toRingHom le_rfl
  left_inv q := Quotient.inductionOn' q fun x => by
    change Ideal.Quotient.mk I (f.symm (f x)) = Ideal.Quotient.mk I x
    simp
  right_inv q := Quotient.inductionOn' q fun y => by
    change Ideal.Quotient.mk _ (f (f.symm y)) = Ideal.Quotient.mk _ y
    simp

/-- `Ideal.absNorm` is preserved under ring isomorphism of rings of integers. -/
lemma absNorm_comap_symm_ringEquiv {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.comap (RingOfIntegers.mapRingEquiv e).symm.toRingHom I) =
      Ideal.absNorm I := by
  simp only [Ideal.absNorm_apply]
  exact (Nat.card_congr (quotientRingEquivOfComapSymm (RingOfIntegers.mapRingEquiv e) I).toEquiv).symm

/-- `IsUnitSurjectivePrime` is preserved under ring isomorphism of number fields. -/
lemma isUnitSurjectivePrime_iff_of_ringEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    IsUnitSurjectivePrime L (heightOneSpectrumEquivOfRingEquiv (RingOfIntegers.mapRingEquiv e) 𝔭) ↔
      IsUnitSurjectivePrime K 𝔭 := by
  let f : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let J : Ideal (𝓞 L) := Ideal.comap f.symm.toRingHom 𝔭.asIdeal
  let qEquiv : (𝓞 K ⧸ 𝔭.asIdeal) ≃+* (𝓞 L ⧸ J) := quotientRingEquivOfComapSymm f 𝔭.asIdeal
  let uTop : (𝓞 K)ˣ ≃* (𝓞 L)ˣ := Units.mapEquiv f.toMulEquiv
  let uBot : (𝓞 K ⧸ 𝔭.asIdeal)ˣ ≃* (𝓞 L ⧸ J)ˣ := Units.mapEquiv qEquiv.toMulEquiv
  have hcomm : ∀ u : (𝓞 K)ˣ, unitQuotientMap (𝓞 L) J (uTop u) = uBot (unitQuotientMap (𝓞 K) 𝔭.asIdeal u) := by
    intro u
    ext
    rfl
  change Function.Surjective (unitQuotientMap (𝓞 L) J) ↔
    Function.Surjective (unitQuotientMap (𝓞 K) 𝔭.asIdeal)
  constructor
  · intro hsurj y
    obtain ⟨v, hv⟩ := hsurj (uBot y)
    refine ⟨uTop.symm v, uBot.injective ?_⟩
    rw [← hcomm (uTop.symm v), uTop.apply_symm_apply, hv]
  · intro hsurj y
    obtain ⟨u, hu⟩ := hsurj (uBot.symm y)
    refine ⟨uTop u, ?_⟩
    rw [hcomm u, hu, uBot.apply_symm_apply]

/-- `unitSurjectivePrimesUpTo` maps bijectively under a field isomorphism `e : K ≃+* L`. -/
lemma image_unitSurjectivePrimesUpTo_eq {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (x : ℝ) :
    (heightOneSpectrumEquivOfRingEquiv (RingOfIntegers.mapRingEquiv e)) ''
        unitSurjectivePrimesUpTo K x =
      unitSurjectivePrimesUpTo L x := by
  let E := heightOneSpectrumEquivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  ext 𝔮
  constructor
  · rintro ⟨𝔭, ⟨hsurj, hnorm⟩, rfl⟩
    refine ⟨(isUnitSurjectivePrime_iff_of_ringEquiv e 𝔭).mpr hsurj, ?_⟩
    have hn : Ideal.absNorm (E 𝔭).asIdeal = Ideal.absNorm 𝔭.asIdeal :=
      absNorm_comap_symm_ringEquiv e 𝔭.asIdeal
    rwa [hn]
  · rintro ⟨hsurj, hnorm⟩
    refine ⟨E.symm 𝔮, ?_, E.apply_symm_apply 𝔮⟩
    have hEq : E (E.symm 𝔮) = 𝔮 := E.apply_symm_apply 𝔮
    refine ⟨(isUnitSurjectivePrime_iff_of_ringEquiv e (E.symm 𝔮)).mp (hEq.symm ▸ hsurj), ?_⟩
    have hn : Ideal.absNorm (E (E.symm 𝔮)).asIdeal = Ideal.absNorm (E.symm 𝔮).asIdeal :=
      absNorm_comap_symm_ringEquiv e (E.symm 𝔮).asIdeal
    rw [hEq] at hn
    rwa [← hn]

/-- Every algebraic number field `(K : Type u)` is `ℚ`-algebra isomorphic to a number field
`K₀ : Type 0` living in universe `0`. -/
theorem exists_typeZero_numberField_algEquiv (K : Type*) [Field K] [NumberField K] :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀) (_ : Algebra ℚ K₀),
      Nonempty (K ≃ₐ[ℚ] K₀) := by
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  let g : ℚ[X] := minpoly ℚ pb.gen
  have hirr : Irreducible g := minpoly.irreducible (Algebra.IsIntegral.isIntegral pb.gen)
  let _ : Fact (Irreducible g) := ⟨hirr⟩
  let K₀ : Type := AdjoinRoot g
  have h₁ : aeval (AdjoinRoot.root g) (minpoly ℚ pb.gen) = 0 := by
    change aeval (AdjoinRoot.root g) g = 0
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root g
  have h₂ : aeval pb.gen g = 0 := minpoly.aeval ℚ pb.gen
  let e : K₀ ≃ₐ[ℚ] K := AdjoinRoot.equiv' g pb h₁ h₂
  have hchar : CharZero K₀ :=
    charZero_of_injective_algebraMap (algebraMap ℚ K₀).injective
  have hfd : FiniteDimensional ℚ K₀ :=
    Module.Finite.equiv e.symm.toLinearEquiv
  let hnf : NumberField K₀ :=
    { to_charZero := hchar
      to_finiteDimensional := hfd }
  exact ⟨K₀, inferInstance, hnf, inferInstance, ⟨e.symm⟩⟩

end TruthMines.EuclideanNumberFields
