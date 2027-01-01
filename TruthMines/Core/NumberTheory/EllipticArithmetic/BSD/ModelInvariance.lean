module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.Definitions
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.PointModelChange
public import TruthMines.Core.NumberTheory.Arith.Relative
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.ModelChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.VariableChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalMinimalPolynomials

/-!
# Weierstrass Coordinate-Change Invariance of `bsdLeadingTerm` and `StrongBSD`

Verifies that every constituent of the intrinsic arithmetic vocabulary
`TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.Definitions` (`WeierstrassCurve.LSeries`,
`HasMeromorphicHasseWeilL`, `Module.finrank ℤ W(F)`, `#W(F)_tors`, `mordellWeilRegulator`,
`(adelicTamagawaMeasure W Set.univ).toReal`, `pointSha`, `bsdLeadingTerm`, and `StrongBSD`) is
strictly invariant under arbitrary `F`-rational Weierstrass coordinate changes `C : VariableChange F`
across all algebraic number fields `F ⊂ ℂ`, without assuming class number `1` or global minimal
Weierstrass models.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open CategoryTheory MeasureTheory groupCohomology WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.Transcendence
open scoped Classical WeierstrassCurve.Affine

section LSeriesInvariance

/-- Pointwise invariance of the exact Mathlib local polynomial of
an elliptic curve over a number field under any rational model change. -/
theorem numberField_localPolynomial_variableChange
    {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    ((C • W).baseChange (p.adicCompletion K)).localPolynomial
      (p.adicCompletionIntegers K) =
    (W.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K) := by
  have hbc : (C • W).baseChange (p.adicCompletion K) =
      C.baseChange (p.adicCompletion K) • W.baseChange (p.adicCompletion K) := by
    simpa [WeierstrassCurve.baseChange, VariableChange.baseChange] using
      (W.map_variableChange C (algebraMap K (p.adicCompletion K))).symm
  have hΔ : (W.baseChange (p.adicCompletion K)).Δ ≠ 0 :=
    (inferInstance : (W.baseChange (p.adicCompletion K)).IsElliptic).isUnit.ne_zero
  rw [hbc]
  exact dvr_localPolynomial_variableChange (p.adicCompletionIntegers K)
    (W.baseChange (p.adicCompletion K)) hΔ (C.baseChange (p.adicCompletion K))

/-- Under any `C : VariableChange K` over a number field `K`, `(C • W).LFunction = W.LFunction`. -/
theorem LFunction_variableChange {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).LFunction = W.LFunction := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
    WeierstrassCurve.localPowerSeries
  congr 1; ext p
  rw [numberField_localPolynomial_variableChange W C p]

/-- Under any `C : VariableChange K` over a number field `K`, `(C • W).LSeries = W.LSeries`. -/
theorem LSeries_variableChange {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).LSeries = W.LSeries := by
  change LSeries ((↑) ∘ (C • W).LFunction) = LSeries ((↑) ∘ W.LFunction)
  rw [LFunction_variableChange W C]

theorem hasMeromorphicHasseWeilL_variableChange_iff {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) (L : ℂ → ℂ) :
    HasMeromorphicHasseWeilL (C • W) L ↔ HasMeromorphicHasseWeilL W L := by
  simp only [HasMeromorphicHasseWeilL, LSeries_variableChange W C]

end LSeriesInvariance

section MordellWeilAndVolumeInvariance

/-- Invariance of `Module.finrank ℤ W(K)` under `C : VariableChange K`. -/
theorem finrank_point_variableChange {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    Module.finrank ℤ (C • W).toAffine.Point = Module.finrank ℤ W.toAffine.Point :=
  (variableChangePointEquiv C W).toIntLinearEquiv.finrank_eq

/-- Additive equivalence between torsion subgroups under a coordinate change. -/
def torsionEquiv_variableChange {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    AddCommGroup.torsion (C • W).toAffine.Point ≃+ AddCommGroup.torsion W.toAffine.Point :=
  let e := variableChangePointEquiv C W
  { toFun := fun x ↦ ⟨e x.1, AddCommGroup.le_comap_torsion e.toAddMonoidHom x.2⟩
    invFun := fun y ↦ ⟨e.symm y.1, AddCommGroup.le_comap_torsion e.symm.toAddMonoidHom y.2⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
    map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1) }

theorem card_torsion_variableChange {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    Nat.card (AddCommGroup.torsion (C • W).toAffine.Point) =
      Nat.card (AddCommGroup.torsion W.toAffine.Point) :=
  Nat.card_congr (torsionEquiv_variableChange W C).toEquiv

/-- Invariance of `mordellWeilRegulator` under `C : VariableChange K`. -/
theorem mordellWeilRegulator_variableChange {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    mordellWeilRegulator (C • W) = mordellWeilRegulator W := by
  obtain ⟨P', hP'_li, hP'_top⟩ := exists_basis_modTorsion (C • W)
  let e := variableChangePointEquiv C W
  let P := fun i ↦ e (P' i)
  have hP_li : LinearIndependent ℤ P := by
    refine LinearIndependent.map' hP'_li e.toIntLinearEquiv.toLinearMap ?_
    rw [LinearEquiv.ker]
  have hP_top : pointLattice W P = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    have hmem' : modTorsion (C • W) (e.symm x) ∈ pointLattice (C • W) P' := by
      rw [hP'_top]; trivial
    rw [pointLattice_eq_span] at hmem' ⊢
    change modTorsion W x ∈ (Submodule.span ℤ (Set.range (modTorsion W ∘ P))).toAddSubgroup
    change modTorsion (C • W) (e.symm x) ∈
      (Submodule.span ℤ (Set.range (modTorsion (C • W) ∘ P'))).toAddSubgroup at hmem'
    let φ : PointsModTorsion (C • W) →+ PointsModTorsion W :=
      QuotientAddGroup.lift _ ((modTorsion W).comp e.toAddMonoidHom) fun t ht ↦
        (QuotientAddGroup.eq_zero_iff _).mpr (AddCommGroup.le_comap_torsion e.toAddMonoidHom ht)
    have hφ : φ (modTorsion (C • W) (e.symm x)) = modTorsion W x := by
      change modTorsion W (e (e.symm x)) = modTorsion W x
      rw [e.apply_symm_apply]
    rw [← hφ]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem'
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · simp only [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro n a _ ha; rw [map_zsmul]; exact Submodule.smul_mem _ n ha
  rw [← numberFieldBsdRegulator_eq_mordellWeilRegulator (C • W) P' hP'_li hP'_top,
    ← numberFieldBsdRegulator_eq_mordellWeilRegulator W P hP_li hP_top]
  exact (numberFieldBsdRegulator_variableChange C W P').symm

/-- Invariance of `(adelicTamagawaMeasure W Set.univ).toReal` under `C : VariableChange K`. -/
theorem adelicTamagawaVolume_variableChange {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (adelicTamagawaMeasure (C • W) Set.univ).toReal =
      (adelicTamagawaMeasure W Set.univ).toReal := by
  congr 1
  have hmap := adelicTamagawaMeasure_map_weierstrassCoordinateChange W C
  have hm : Measurable (adelicWeierstrassCoordinateChange W C :
      NativeAdelicPoint (C • W) → NativeAdelicPoint W) :=
    (adelicWeierstrassCoordinateChange W C).continuous.measurable
  have huniv : Measure.map (adelicWeierstrassCoordinateChange W C)
      (adelicTamagawaMeasure (C • W)) Set.univ = adelicTamagawaMeasure W Set.univ :=
    congrArg (fun μ ↦ μ Set.univ) hmap
  rwa [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ] at huniv

end MordellWeilAndVolumeInvariance



/-- **Weierstrass coordinate-change invariance of `bsdLeadingTerm F W`**. -/
theorem bsdLeadingTerm_variableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    bsdLeadingTerm F (C • W) = bsdLeadingTerm F W := by
  simp only [bsdLeadingTerm_eq_of_decEq]
  rw [Nat.card_congr (pointShaEquiv_variableChange F W C).toEquiv,
    adelicTamagawaVolume_variableChange W C,
    mordellWeilRegulator_variableChange W C,
    card_torsion_variableChange W C]

/-- **Weierstrass coordinate-change invariance of `StrongBSD F W`**. -/
theorem strongBSD_variableChange_iff (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    StrongBSD F (C • W) ↔ StrongBSD F W := by
  unfold StrongBSD
  rw [Equiv.finite_iff (pointShaEquiv_variableChange F W C).toEquiv]
  simp only [hasMeromorphicHasseWeilL_variableChange_iff W C,
    finrank_point_variableChange W C, bsdLeadingTerm_variableChange F W C]

end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
