/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteNormChart

/-! # The norm of a principal divisor for finite dominant morphisms
The order at each codimension-one point of an integral Noetherian target
is the sum of the source orders weighted by their actual residue degrees.
Neither normality, separability, nor affineness is assumed. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FractionRing.liftAlgebra

private theorem affine_norm_coefficient {A B : CommRingCat.{u}} [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [IsNoetherianRing B] (φ : A ⟶ B)
    [IsFinite (Spec.map φ)] [IsDominant (Spec.map φ)] (y : Spec A) (hy : coheight y = 1)
    (z : (Spec B).functionField) (hz : z ≠ 0) :
    (Spec A).ord (schemeFieldNorm (Spec.map φ) z) y =
      ∑ᶠ x : (Spec.map φ) ⁻¹' {y}, ((Spec.map φ).residueDegree x.1 : ℤ) *
        (Spec B).ord z x.1 := by
  let : Algebra A B := φ.hom.toAlgebra
  let : Module.Finite A B := (IsFinite.SpecMap_iff φ).mp inferInstance
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr (by
    intro a b hab
    apply IsFractionRing.injective A (Spec A).functionField
    apply (functionFieldMapOfGeneric (Spec.map φ) (map_generic_of_dominant _)).hom.injective
    rw [affine_pull_constants,affine_pull_constants]
    exact congrArg (algebraMap B (Spec B).functionField) hab)
  let z₀ := (FractionRing.algEquiv B (Spec B).functionField).symm z
  have h0 : affineRatFunction B z₀ = z := (FractionRing.algEquiv B _).apply_symm_apply _
  have hz₀ : z₀ ≠ 0 := fun h ↦ hz (h0.symm.trans (h ▸ map_zero _))
  let e : y.asIdeal.primesOver B ≃ ((Spec.map φ) ⁻¹' {y}) :=
    { toFun := fun q ↦ ⟨⟨q.1,q.prop.1⟩,PrimeSpectrum.ext q.prop.2.over.symm⟩
      invFun := fun q ↦ ⟨q.1.asIdeal,q.1.isPrime,⟨(congrArg PrimeSpectrum.asIdeal
        (show (Spec.map φ) q.1 = y from q.prop)).symm⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← h0,affine_schemeFieldNorm φ rfl]
  refine (finite_norm_principal_coefficient y.asIdeal ((idealHeight_eq_coheight A y).trans hy) z₀ hz₀).trans ?_
  exact finsum_eq_of_bijective e e.bijective (fun _ ↦ rfl)

/-- The norm-divisor coefficient identity descends from any open cartesian
chart square: orders commute with restriction, and the entire weighted fibre
is unchanged. -/
theorem norm_order_of_chart {X Y X' Y' : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral X'] [IsIntegral Y']
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    (f : X ⟶ Y) (f' : X' ⟶ Y') [IsDominant f] [IsDominant f']
    (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : f' ≫ j = i ≫ f) (hr : Set.range i = f ⁻¹' Set.range j)
    (z : X.functionField) (y' : Y')
    (hh : Y'.ord (schemeFieldNorm f' ((openFunctionFieldIso i).hom z)) y' =
      ∑ᶠ x : f' ⁻¹' {y'}, (f'.residueDegree x.1 : ℤ) * X'.ord ((openFunctionFieldIso i).hom z) x.1) :
    Y.ord (schemeFieldNorm f z) (j y') =
      ∑ᶠ x : f ⁻¹' {j y'}, (f.residueDegree x.1 : ℤ) * X.ord z x.1 := by
  rw [← order_restrict_open j,schemeFieldNorm_open_square f f' i j h,hh]
  let e := chartFiberEquiv f f' i j h hr y'
  apply finsum_eq_of_bijective e e.bijective
  intro x'
  have hw := congrArg (fun t : X' ⟶ Y ↦ t.residueDegree x'.1) h
  simp only [scheme_residueDegree_comp,residueDegree_of_surjective_stalk j,
    residueDegree_of_surjective_stalk i,one_mul,mul_one] at hw
  change (f'.residueDegree x'.1 : ℤ) * X'.ord ((openFunctionFieldIso i).hom z) x'.1 =
    (f.residueDegree (i x'.1) : ℤ) * X.ord z (i x'.1)
  rw [hw,order_restrict_open i]

/-- Finite norm formula on arbitrary integral, locally Noetherian schemes,
with the generic-field norm attached to the morphism and all residue degrees,
including inseparable ones. This is the equal-dimensional finite case of
Stacks Project, Tag 02RS. -/
theorem finite_norm_order {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (z : X.functionField) (hz : z ≠ 0) (y : Y) (hy : coheight y = 1) :
    Y.ord (schemeFieldNorm f z) y =
      ∑ᶠ x : f ⁻¹' {y}, (f.residueDegree x.1 : ℤ) * X.ord z x.1 := by
  obtain ⟨_,⟨U,hU,rfl⟩,hyU,-⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ (⊤ : Y.Opens) from trivial) isOpen_univ
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let : Nonempty U := ⟨⟨y,hyU⟩⟩
  have hg : genericPoint Y ∈ U := ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
    ⟨y,Set.mem_univ y,hyU⟩
  let : Nonempty V := ⟨⟨genericPoint X,show f (genericPoint X) ∈ U from map_generic_of_dominant f ▸ hg⟩⟩
  let A := Γ(Y,U)
  let B := Γ(X,V)
  let : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  let : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  let φ : A ⟶ B := f.app U
  let f' := Spec.map φ
  let i := hV.fromSpec
  let j := hU.fromSpec
  let : IsFinite f' := (IsFinite.SpecMap_iff φ).mpr (f.finite_app U hU)
  let := IsSchemeTheoreticallyDominant.of_isDominant f
  let : IsDominant f' := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom).mpr (by
    rw [(RingHom.injective_iff_ker_eq_bot φ.hom).mp (f.app_injective U)]
    exact bot_le)⟩
  have h : f' ≫ j = i ≫ f := by
    change Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f
    rw [Scheme.Hom.app_eq_appLE,IsAffineOpen.SpecMap_appLE_fromSpec]
  have hr : Set.range i = f ⁻¹' Set.range j := by rw [hV.range_fromSpec,hU.range_fromSpec]; rfl
  have hmem : y ∈ Set.range j := by rw [hU.range_fromSpec]; exact hyU
  obtain ⟨y', rfl⟩ := hmem
  have hy' : coheight y' = 1 := (j.isOpenEmbedding.coheight_eq j).symm.trans hy
  let z' := (openFunctionFieldIso i).hom z
  have hz' : z' ≠ 0 := (isUnit_iff_ne_zero.mpr hz).map (openFunctionFieldIso i).hom.hom |>.ne_zero
  exact norm_order_of_chart f f' i j h hr z y' (affine_norm_coefficient φ y' hy' z' hz')

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
