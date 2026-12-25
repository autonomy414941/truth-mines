module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TruthMines.Core.NumberTheory.EuclideanNumberFields.MotzkinFiltration

/-!
# Universe Transfer and Ring-Isomorphism Invariance for Number Fields

Because analytic modules in `TruthMines.Core.NumberTheory` (such as
`ExtendedRiemannHypothesis.dedekindZeta_criticalLine`) are formulated at `Type 0`, whereas the
headline theorems in `TruthMines.Core.NumberTheory.EuclideanNumberFields.Main` quantify universe-polymorphically over
`(K : Type*) [Field K] [NumberField K]`, this module constructs for any number field `K : Type u` an
isomorphic `ℚ`-algebra number field `K₀ : Type 0` (`AdjoinRoot (minpoly ℚ pb.gen)`) and proves
that all Euclidean, unit-group, discriminant, and prime-ideal unit-surjectivity predicates are
invariant under `K ≃ₐ[ℚ] K₀`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EuclideanNumberFields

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

/-- Infinitude of the unit group is invariant under ring isomorphism. -/
theorem infinite_units_iff_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) :
    Infinite Rˣ ↔ Infinite Sˣ :=
  (Units.mapEquiv f.toMulEquiv).toEquiv.infinite_iff

/-- `Ideal.absNorm` is preserved under ring isomorphism of rings of integers. -/
lemma absNorm_comap_symm_ringEquiv {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.comap (RingOfIntegers.mapRingEquiv e).symm.toRingHom I) =
      Ideal.absNorm I := by
  let f : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  simp only [Ideal.absNorm_apply]
  exact (Nat.card_congr
    (Ideal.quotientEquiv I (Ideal.comap f.symm.toRingHom I) f
      (Ideal.map_comap_of_equiv f).symm).toEquiv).symm

/-- `IsUnitSurjectivePrime` is preserved under ring isomorphism of number fields. -/
lemma isUnitSurjectivePrime_iff_of_ringEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    IsUnitSurjectivePrime L (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) 𝔭) ↔
      IsUnitSurjectivePrime K 𝔭 := by
  let f : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let J : Ideal (𝓞 L) := Ideal.comap f.symm.toRingHom 𝔭.asIdeal
  let qEquiv : (𝓞 K ⧸ 𝔭.asIdeal) ≃+* (𝓞 L ⧸ J) :=
    Ideal.quotientEquiv 𝔭.asIdeal J f (Ideal.map_comap_of_equiv f).symm
  let uTop : (𝓞 K)ˣ ≃* (𝓞 L)ˣ := Units.mapEquiv f.toMulEquiv
  let uBot : (𝓞 K ⧸ 𝔭.asIdeal)ˣ ≃* (𝓞 L ⧸ J)ˣ := Units.mapEquiv qEquiv.toMulEquiv
  have hcomm : ∀ u : (𝓞 K)ˣ, (Units.map (Ideal.Quotient.mk J).toMonoidHom) (uTop u) = uBot ((Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom) u) := by
    intro u
    ext
    rfl
  change Function.Surjective ((Units.map (Ideal.Quotient.mk J).toMonoidHom)) ↔
    Function.Surjective ((Units.map (Ideal.Quotient.mk 𝔭.asIdeal).toMonoidHom))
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
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)) ''
        unitSurjectivePrimesUpTo K x =
      unitSurjectivePrimesUpTo L x := by
  let E := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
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
    ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀),
      Nonempty (@AlgEquiv ℚ K K₀ _ _ _ DivisionRing.toRatAlgebra DivisionRing.toRatAlgebra) := by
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
  let f : K ≃+* K₀ := e.symm.toRingEquiv
  exact ⟨K₀, inferInstance, hnf,
    ⟨AlgEquiv.ofRingEquiv (f := f) (fun q => RingHom.map_rat_algebraMap f.toRingHom q)⟩⟩

end TruthMines.Core.NumberTheory.EuclideanNumberFields
