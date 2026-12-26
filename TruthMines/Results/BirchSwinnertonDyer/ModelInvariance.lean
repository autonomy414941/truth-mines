module

public import TruthMines.Results.BirchSwinnertonDyer.Statement
public import TruthMines.Core.NumberTheory.Arith.Relative
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.ModelChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.Transport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalMinimalPolynomials

/-!
# Weierstrass Coordinate-Change Invariance of `bsdLeadingTerm` and `StrongBSD`

Verifies that every constituent of the flagship open-problem specification
`TruthMines.Results.BirchSwinnertonDyer.Statement` (`WeierstrassCurve.LSeries`,
`HasMeromorphicHasseWeilL`, `Module.finrank ℤ W(F)`, `#W(F)_tors`, `mordellWeilRegulator`,
`(adelicTamagawaMeasure W Set.univ).toReal`, `pointSha`, `bsdLeadingTerm`, and `StrongBSD`) is
strictly invariant under arbitrary `F`-rational Weierstrass coordinate changes `C : VariableChange F`
across all algebraic number fields `F ⊂ ℂ`, without assuming class number `1` or global minimal
Weierstrass models.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.BirchSwinnertonDyer

open CategoryTheory MeasureTheory WeierstrassCurve WeierstrassCurve.Affine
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

/-- Under any `C : VariableChange K` over a number field `K`, `(C • W).LFunction = W.LFunction`. -/
theorem LFunction_variableChange {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).LFunction = W.LFunction := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
    WeierstrassCurve.localPowerSeries
  congr 1; ext p
  have hbc : (C • W).baseChange (p.adicCompletion K) =
      C.baseChange (p.adicCompletion K) • W.baseChange (p.adicCompletion K) := by
    simpa [WeierstrassCurve.baseChange, VariableChange.baseChange] using
      (W.map_variableChange C (algebraMap K (p.adicCompletion K))).symm
  have hΔ : (W.baseChange (p.adicCompletion K)).Δ ≠ 0 :=
    (inferInstance : (W.baseChange (p.adicCompletion K)).IsElliptic).isUnit.ne_zero
  have hpoly : ((C • W).baseChange (p.adicCompletion K)).localPolynomial
      (p.adicCompletionIntegers K) =
      (W.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K) := by
    rw [hbc]
    exact dvr_localPolynomial_variableChange (p.adicCompletionIntegers K)
      (W.baseChange (p.adicCompletion K)) hΔ (C.baseChange (p.adicCompletion K))
  rw [hpoly]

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

theorem map_mem_torsion {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {a : A} (ha : a ∈ AddCommGroup.torsion A) :
    f a ∈ AddCommGroup.torsion B := by
  obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ha
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hna, map_zero]⟩

/-- Additive isomorphism between torsion subgroups induced by `C : VariableChange K`. -/
def torsionEquiv_variableChange {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    AddCommGroup.torsion (C • W).toAffine.Point ≃+ AddCommGroup.torsion W.toAffine.Point :=
  let e := variableChangePointEquiv C W
  { toFun := fun x ↦ ⟨e x.1, map_mem_torsion e.toAddMonoidHom x.2⟩
    invFun := fun y ↦ ⟨e.symm y.1, map_mem_torsion e.symm.toAddMonoidHom y.2⟩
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
        (QuotientAddGroup.eq_zero_iff _).mpr (map_mem_torsion e.toAddMonoidHom ht)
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

section ShaInvariance

def baseChangedVariableChangePointEquiv {K L : Type*} [Field K] [Field L] [DecidableEq L]
    [Algebra K L] (C : VariableChange K) (W : WeierstrassCurve K) :
    ((C • W).toAffine ⁄ L).Point ≃+ (W.toAffine ⁄ L).Point :=
  let hbc : ((C • W).toAffine ⁄ L) = ((C.baseChange L) • W.baseChange L).toAffine := by
    change ((C • W).baseChange L).toAffine = ((C.baseChange L) • W.baseChange L).toAffine
    congr 1
    simpa [WeierstrassCurve.baseChange, VariableChange.baseChange] using
      (W.map_variableChange C (algebraMap K L)).symm
  (affineCurveEqPointEquiv hbc).trans
    ((variableChangePointEquiv (C.baseChange L) (W.baseChange L)).trans
      (affineCurveEqPointEquiv rfl))

theorem baseChangedVariableChangePointEquiv_comm_map
    {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂] [DecidableEq L₁] [DecidableEq L₂]
    [Algebra K L₁] [Algebra K L₂]
    (C : VariableChange K) (W : WeierstrassCurve K)
    (σ : L₁ →ₐ[K] L₂) (P : ((C • W).toAffine ⁄ L₁).Point) :
    baseChangedVariableChangePointEquiv C W (Point.map (W' := (C • W).toAffine) σ P) =
      Point.map (W' := W.toAffine) σ (baseChangedVariableChangePointEquiv C W P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.some _ _ _ = Point.map σ (Point.some _ _ _)
    rw [Point.map_some, Point.some.injEq]
    simp only [variableChangeX, variableChangeY, VariableChange.baseChange, VariableChange.map,
      Units.coe_map, MonoidHom.coe_ofClass, AlgHom.commutes, map_add, map_mul, map_pow]
    exact ⟨trivial, trivial⟩

attribute [local instance] qbAlg

theorem baseChangedVariableChangePointEquiv_symm_comm_map
    {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂] [DecidableEq L₁] [DecidableEq L₂]
    [Algebra K L₁] [Algebra K L₂]
    (C : VariableChange K) (W : WeierstrassCurve K)
    (σ : L₁ →ₐ[K] L₂) (P : (W.toAffine ⁄ L₁).Point) :
    (baseChangedVariableChangePointEquiv C W).symm (Point.map (W' := W.toAffine) σ P) =
      Point.map (W' := (C • W).toAffine) σ ((baseChangedVariableChangePointEquiv C W).symm P) := by
  apply (baseChangedVariableChangePointEquiv C W).injective
  rw [AddEquiv.apply_symm_apply, baseChangedVariableChangePointEquiv_comm_map,
    AddEquiv.apply_symm_apply]

def pointRepHom_variableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) (C : VariableChange F) :
    pointRep (C • W) ⟶ pointRep W :=
  Rep.ofHom ⟨(baseChangedVariableChangePointEquiv (L := qbar) C W).toIntLinearEquiv.toLinearMap,
    fun g ↦ LinearMap.ext fun P ↦
      baseChangedVariableChangePointEquiv_comm_map C W (GKEquiv F g).toAlgHom P⟩

def pointRepInv_variableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) (C : VariableChange F) :
    pointRep W ⟶ pointRep (C • W) :=
  Rep.ofHom
    ⟨(baseChangedVariableChangePointEquiv (L := qbar) C W).symm.toIntLinearEquiv.toLinearMap,
      fun g ↦ LinearMap.ext fun P ↦
        baseChangedVariableChangePointEquiv_symm_comm_map C W (GKEquiv F g).toAlgHom P⟩

def absPointRepHom_variableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) (W : WeierstrassCurve F) (C : VariableChange F) :
    absPointRep F v.Completion (C • W) ⟶ absPointRep F v.Completion W :=
  Rep.ofHom
    ⟨(baseChangedVariableChangePointEquiv
        (L := AlgebraicClosure v.Completion) C W).toIntLinearEquiv.toLinearMap,
      fun σ ↦ LinearMap.ext fun P ↦
        baseChangedVariableChangePointEquiv_comm_map C W
          (absAutOver F v.Completion σ).toAlgHom P⟩

def absPointRepInv_variableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) (W : WeierstrassCurve F) (C : VariableChange F) :
    absPointRep F v.Completion W ⟶ absPointRep F v.Completion (C • W) :=
  Rep.ofHom
    ⟨(baseChangedVariableChangePointEquiv
        (L := AlgebraicClosure v.Completion) C W).symm.toIntLinearEquiv.toLinearMap,
      fun σ ↦ LinearMap.ext fun P ↦
        baseChangedVariableChangePointEquiv_symm_comm_map C W
          (absAutOver F v.Completion σ).toAlgHom P⟩

/-- Helper transporting vanishing under `placePointH1Map` along an equivariant coordinate change. -/
theorem placePointH1Map_nativeCoeffMap_eq_zero
    (F : IntermediateField ℚ ℂ) [NumberField F] (v : Place F)
    {W₁ W₂ : WeierstrassCurve F}
    (f : pointRep W₁ ⟶ pointRep W₂)
    (fv : absPointRep F v.Completion W₁ ⟶ absPointRep F v.Completion W₂)
    (hinter : ∀ P : GeometricPoints W₁,
      (placePointCoeff F v W₂).hom (f.hom P) = fv.hom ((placePointCoeff F v W₁).hom P))
    (x : nativeH1 (pointRep W₁))
    (hx : placePointH1Map F v W₁ x = 0) :
    placePointH1Map F v W₂ (nativeCoeffMap f x) = 0 := by
  have hLC₁ := locallyConstant_pointOrbit W₁
  have hLC₂ := locallyConstant_pointOrbit W₂
  have hLCv₁ := absPointRep_locallyConstant F v.Completion W₁
  have hLCv₂ := absPointRep_locallyConstant F v.Completion W₂
  obtain ⟨z, _, hz⟩ :=
    (mem_continuousClasses_iff (pointRep W₁) (discreteH1Comparison (pointRep W₁) hLC₁ x).val).1
      (discreteH1Comparison (pointRep W₁) hLC₁ x).prop
  obtain ⟨b₁, hb₁⟩ :=
    (nativeH1_map_eq_zero_iff (gkPlaceRestriction F v) (placePointCoeff F v W₁)
      hLC₁ hLCv₁ x z hz).mp hx
  let z₂ := groupCohomology.mapCocycles₁ (MonoidHom.id (GK F)) f z
  have hz₂ : groupCohomology.H1π (pointRep W₂) z₂ =
      (discreteH1Comparison (pointRep W₂) hLC₂ (nativeCoeffMap f x)).val := by
    rw [discreteH1Comparison_natural f hLC₁ hLC₂ x]
    change groupCohomology.H1π (pointRep W₂) z₂ =
      groupCohomology.map (MonoidHom.id (GK F)) f 1 (discreteH1Comparison (pointRep W₁) hLC₁ x).val
    rw [← hz, groupCohomology.H1π_comp_map_apply]
  refine (nativeH1_map_eq_zero_iff (gkPlaceRestriction F v) (placePointCoeff F v W₂)
    hLC₂ hLCv₂ (nativeCoeffMap f x) z₂ hz₂).mpr ⟨fv.hom b₁, fun σ ↦ ?_⟩
  have hcoc : z₂ (gkPlaceRestriction F v σ) = f.hom (z (gkPlaceRestriction F v σ)) := rfl
  rw [hcoc, hinter (z (gkPlaceRestriction F v σ)), hb₁ σ, map_sub]
  have hρ := LinearMap.congr_fun (fv.hom.isIntertwining' σ) b₁
  dsimp at hρ ⊢
  rw [hρ]

/-- Additive isomorphism `Ш((C • W)/F) ≃+ Ш(W/F)` under any `C : VariableChange F`. -/
def pointShaEquiv_variableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) (C : VariableChange F) :
    pointSha F (C • W) ≃+ pointSha F W := by
  let fHom := pointRepHom_variableChange F W C
  let fInv := pointRepInv_variableChange F W C
  let fvHom := fun v : Place F ↦ absPointRepHom_variableChange F v W C
  let fvInv := fun v : Place F ↦ absPointRepInv_variableChange F v W C
  have hLC_CW := locallyConstant_pointOrbit (C • W)
  have hLC_W := locallyConstant_pointOrbit W
  have hleft : ∀ x : nativeH1 (pointRep (C • W)), nativeCoeffMap fInv (nativeCoeffMap fHom x) = x := by
    intro x
    apply (discreteH1Comparison (pointRep (C • W)) hLC_CW).injective
    apply Subtype.ext
    obtain ⟨z, _, hz⟩ :=
      (mem_continuousClasses_iff _ (discreteH1Comparison _ hLC_CW x).val).1
        (discreteH1Comparison _ hLC_CW x).prop
    rw [discreteH1Comparison_natural fInv hLC_W hLC_CW,
      discreteH1Comparison_natural fHom hLC_CW hLC_W]
    change groupCohomology.map (MonoidHom.id (GK F)) fInv 1
      (groupCohomology.map (MonoidHom.id (GK F)) fHom 1
        (discreteH1Comparison _ hLC_CW x).val) = (discreteH1Comparison _ hLC_CW x).val
    rw [← hz, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply]
    congr 1
    ext g
    exact (baseChangedVariableChangePointEquiv (L := qbar) C W).symm_apply_apply (z g)
  have hright : ∀ y : nativeH1 (pointRep W), nativeCoeffMap fHom (nativeCoeffMap fInv y) = y := by
    intro y
    apply (discreteH1Comparison (pointRep W) hLC_W).injective
    apply Subtype.ext
    obtain ⟨z, _, hz⟩ :=
      (mem_continuousClasses_iff _ (discreteH1Comparison _ hLC_W y).val).1
        (discreteH1Comparison _ hLC_W y).prop
    rw [discreteH1Comparison_natural fHom hLC_CW hLC_W,
      discreteH1Comparison_natural fInv hLC_W hLC_CW]
    change groupCohomology.map (MonoidHom.id (GK F)) fHom 1
      (groupCohomology.map (MonoidHom.id (GK F)) fInv 1
        (discreteH1Comparison _ hLC_W y).val) = (discreteH1Comparison _ hLC_W y).val
    rw [← hz, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply]
    congr 1
    ext g
    exact (baseChangedVariableChangePointEquiv (L := qbar) C W).apply_symm_apply (z g)
  refine
    { toFun := fun x ↦ ⟨nativeCoeffMap fHom x.1, fun v ↦
        placePointH1Map_nativeCoeffMap_eq_zero F v fHom (fvHom v)
          (fun P ↦ (baseChangedVariableChangePointEquiv_comm_map C W (placeQbarMap F v) P).symm)
          x.1 (x.2 v)⟩
      invFun := fun y ↦ ⟨nativeCoeffMap fInv y.1, fun v ↦
        placePointH1Map_nativeCoeffMap_eq_zero F v fInv (fvInv v)
          (fun P ↦ (baseChangedVariableChangePointEquiv_symm_comm_map C W (placeQbarMap F v) P).symm)
          y.1 (y.2 v)⟩
      left_inv := fun x ↦ Subtype.ext (hleft x.1)
      right_inv := fun y ↦ Subtype.ext (hright y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }

end ShaInvariance

/-- **Weierstrass coordinate-change invariance of `bsdLeadingTerm F W`**. -/
theorem bsdLeadingTerm_variableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    bsdLeadingTerm F (C • W) = bsdLeadingTerm F W := by
  unfold bsdLeadingTerm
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

end TruthMines.Results.BirchSwinnertonDyer
