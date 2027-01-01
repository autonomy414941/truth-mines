/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceCharts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorAffineZeroSection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.IntegralRelativeProjectivization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCodimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldCycleDimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedConeEmbedding

/-! # Expected-codimension tests of regular immersions
Over an integral inverse-image centre of finite type over a field, if the test
closed immersion is also regular of the original codimension, its intrinsic
normal cone is the entire pulled normal bundle, without assuming a flat test. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open Projectivization VectorTotalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)

theorem totalIntegral [IsIntegral X] : IsIntegral (total E d he) := by
  have : IsIntegral (completion E d he) :=
    Relative.projectivization_integral (augmented E) d (augmented_hasLocalFrames E d he)
  have : Nonempty (total E d he) := ⟨affineZero E d he (genericPoint X)⟩
  exact isIntegral_of_isOpenImmersion (affineEmbedding E d he)

variable {Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- A closed immersion between integral schemes of equal generic dimension is an isomorphism.
The dimension function can be arbitrary: no perfectness or algebraic closure is required. -/
theorem iso_of_closed_of_generic_dimension (j : Y ⟶ X) [IsClosedImmersion j]
    (δ : CycleDimensionFunction X)
    (eq : (δ.onClosed j).dim (genericPoint Y) = δ.dim (genericPoint X)) : IsIso j := by
  have h : j (genericPoint Y) = genericPoint X := by
    by_contra hn
    have lt := δ.dim_lt_generic (j (genericPoint Y)) hn
    change δ.dim (j (genericPoint Y)) = _ at eq
    omega
  have : Surjective j := ⟨by
    intro x
    exact ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_closed
      j.isClosedEmbedding.isClosed_range ⟨genericPoint Y,h⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective j

section
variable {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
  [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B]
  {K : Type u} [Field K] (l : A ⟶ B) [LocallyOfFiniteType l] [QuasiCompact l] [Flat l]
  (s : B ⟶ Spec (.of K)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension l r)

include hr in
theorem generic_dimension_flat_pure :
    (CycleDimensionFunction.ofField (l ≫ s)).dim (genericPoint A) =
      (CycleDimensionFunction.ofField s).dim (genericPoint B) + r := by
  let p := (CycleDimensionFunction.ofField s).dim (genericPoint B)
  have hB : fundamentalCycle B ∈ degreeCycles (.ofField s) p := by
    rw [fundamentalCycle_eq_pointBasisOne]
    exact pointBasisOne_mem_degree _ _ _ rfl
  let b := fiberPullGraded l s hr p ⟨fundamentalCycle B,hB⟩
  have hA : fundamentalCycle A ∈ degreeCycles (.ofField (l ≫ s)) (p+r) := by
    rw [←fiberPullCycle_fundamental l]
    exact b.property
  exact (mem_degreeCycles _ _ _).mp hA (genericPoint A) (by simp [fundamentalCycle_of_integral])
end

section
variable {B : Scheme.{u}} [IsIntegral B] {K : Type u} [Field K]
  (F G : B.Modules) (r : ℕ) (hF : HasLocalFrames F r) (hG : HasLocalFrames G r)
local notation "V₁" => total F r hF
local notation "V₂" => total G r hG
local notation "p₁" => projection F r hF
local notation "p₂" => projection G r hG

/-- A closed immersion over an integral base between equally ranked vector bundles
is an isomorphism as soon as the base has finite type over a field. -/
theorem iso_over_equalRankBundles (s : B ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] (m : V₁ ⟶ V₂) [IsClosedImmersion m] (hm : m ≫ p₂ = p₁) :
    IsIso m := by
  let := noetherianOverField s
  let := noetherianOverField ((p₁) ≫ s)
  let := noetherianOverField ((p₂) ≫ s)
  let := totalIntegral F r hF
  let := totalIntegral G r hG
  apply iso_of_closed_of_generic_dimension m (.ofField ((p₂) ≫ s))
  rw [ofField_onClosed,ofField_congr (show m ≫ (p₂) ≫ s = (p₁) ≫ s by rw [←Category.assoc,hm]),
    generic_dimension_flat_pure (p₁) s (pureFibers F r hF),
    generic_dimension_flat_pure (p₂) s (pureFibers G r hG)]
end

open NormalDeformation
section
variable {U T : Scheme.{u}} (f : T ⟶ U) (I : U.IdealSheafData)
local notation "J" => I.comap f
variable (r : ℕ) (h : LocallyRegularSequence I r)

theorem coneEmbedding_iso_of_regular_test {K : Type u} [Field K]
    (s : (J).subscheme ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]
    [IsIntegral (J).subscheme] (hJ : LocallyRegularSequence (J) r) :
    IsIso (refinedConeEmbedding f I r h) := by
  let e := regularConeIso (J) r hJ
  let i := refinedConeEmbedding f I r h
  let m := e.inv ≫ i
  have wm : m ≫ pulledNormalProjection f I r h = bundleProjection (J) r hJ := by
    dsimp only [m,i]
    rw [Category.assoc,refinedConeEmbedding_over,←regularConeIso_over (J) r hJ]
    exact e.inv_hom_id_assoc _
  have : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion (e.inv ≫ i))
  have : IsIso m := iso_over_equalRankBundles (conormalModule (J)) (pulledConormal f I)
    r (NormalDeformation.he (J) r hJ) (pulledFrames f I r h) s m wm
  have hii : i = e.hom ≫ m := by simp [m]
  change IsIso i
  rw [hii]
  infer_instance
end

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
end
