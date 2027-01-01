/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.TautologicalTimeSection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.UniversalQuotientChartSections
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalQuotient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback

/-! # The scalar mark evaluated on a whole tautological chart -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X : Scheme.{u}} (E : X.Modules) (c : ℕ) (hE : HasLocalFrames E c)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "A" => augmented E
local notation "ha" => augmented_hasLocalFrames E c hE
local notation "π" => Relative.projection A (c+1) ha


/-- The polynomial formula holds on the entire affine-base Proj chart,
not merely over a chosen standard homogeneous open. -/
theorem tautologicalTime_on_chart (U : FramedAffine A (c+1)) :
    let j := Relative.chartIn A (c+1) ha U
    ((twistOnChart A (c+1) ha 1 U).hom.app ⊤)
      (pullModuleSection j (Relative.twist A (c+1) ha 1) ⊤ (tautologicalTime E c hE)) =
    rawSection A (c+1) ha U ⊤ ((augmentedSections E U.val.val).symm (0,1)) := by
  dsimp only
  refine (twistOnChart_section A (c+1) ha 1 U ⊤ (tautologicalTime E c hE)).trans ?_
  let W := vertical A (c+1) ha U
  let j := Relative.chartIn A (c+1) ha U
  let q := limit.π (twistDiagram A (c+1) ha 1) (op U)
  have hn := hom_on_restricted_section q (show W ≤ ⊤ from le_top) (tautologicalTime E c hE)
  have hc := tautologicalTime_component E c hE U
  have ht := hn.symm.trans hc
  apply Subtype.ext
  funext x
  have loc : j x.val ∈ W := by
    have hh := Relative.chartRange A (c+1) ha U
    exact hh.le (show j x.val ∈ j.opensRange from ⟨x.val,rfl⟩)
  exact congrArg (fun z : Γ((twistDiagram A (c+1) ha 1).obj (op U),W) ↦
    z.val ⟨x.val,loc⟩) ht
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
