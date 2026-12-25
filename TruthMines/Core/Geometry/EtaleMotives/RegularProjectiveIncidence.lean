/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.UnimodularSectionNeighborhood
public import TruthMines.Core.Geometry.EtaleMotives.UniversalQuotientChartSections
public import TruthMines.Core.Geometry.EtaleMotives.TopChernQuotientInduction

/-! # Regularity of the universal incidence hyperplane away from the section zeros

The relative projectivization imposes the actual degree-one equation, not
its reduction. On the inverse image of a unimodular neighborhood it cuts
out a Cartier divisor, also over nonreduced, non-Cohen-Macaulay bases. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.VectorSection
open Projectivization Relative TruthMines.Core.Algebra.SymmetricGrading
universe u
variable {X Y : Scheme.{u}} {E : X.Modules} {r : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem pullSections_global (f : Y ⟶ X) (v : Γ(E,⊤))
    (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) :
    pullSections f U W h (sectionValue v U) = sectionValue (pullModuleSection f E ⊤ v) W := by
  change ((Scheme.Modules.pullback f).obj E).presheaf.map (homOfLE h).op (pullModuleSection f E U
    (E.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op v)) = _
  rw [pullModuleSection_restrict,←ConcreteCategory.comp_apply,←Functor.map_comp]
  rfl

variable (hE : HasLocalFrames E r) [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- Over a primitive chart, a scalar annihilating the universal quotient section
really vanishes in the structure sheaf of P(E), not just at its geometric points. -/
theorem incidence_smul_eq_zero (v : Γ(E,⊤)) (A : FramedAffine E r)
    (hn : SymmetricAlgebra.ι Γ(X,A.val.val) Γ(E,A.val.val) (sectionValue v A.val.val) ∈
      nonZeroDivisors (SymmetricAlgebra Γ(X,A.val.val) Γ(E,A.val.val)))
    (W : (projectivization E r hE).Opens) (hw : W ≤ vertical E r hE A) (a : Γ(projectivization E r hE,W))
    (ha : a • sectionValue ((tautologicalQuotient E r hE).app ⊤
      (pullModuleSection (projection E r hE) E ⊤ v)) W = 0) : a = 0 := by
  let j := chartIn E r hE A
  let π := projection E r hE
  let S := j ⁻¹ᵁ W
  let q := tautologicalQuotient E r hE
  let m := pullModuleSection π E ⊤ v
  let t := q.app ⊤ m
  let L := twist E r hE 1
  let e := twistOnChart E r hE 1 A
  let V := vertical E r hE A
  have hs : S ≤ j ⁻¹ᵁ V := (Opens.map j.base).monotone hw
  have hp := twistOnChart_quotient_restricted E r hE A (sectionValue v A.val.val) S hs
  have hem : pullModuleSection π E A.val.val (sectionValue v A.val.val) = sectionValue m V := by
    exact pullModuleSection_restrict π le_top v
  change e.hom.app S (((Scheme.Modules.pullback j).map q).app S
    (pullSections j V S hs (pullModuleSection π E A.val.val (sectionValue v A.val.val)))) = _ at hp
  have hq : q.app V (sectionValue m V) = sectionValue t V := hom_on_restricted_section q le_top m
  rw [pullSections_natural,hem,hq,pullSections_global] at hp
  have ht : e.hom.app S (pullModuleSection j L W (sectionValue t W)) =
      ProjTwist.polynomialSection _ 1 (op S) (degreeOne E r A (sectionValue v A.val.val)) := by
    rw [show pullModuleSection j L W (sectionValue t W) = sectionValue (pullModuleSection j L ⊤ t) S from
      pullModuleSection_restrict j le_top t]
    exact hp
  have hz : j.app W a • (pullModuleSection j L W (sectionValue t W)) = 0 := by
    rw [←pullModuleSection_smul,ha]
    exact map_zero _
  have hz' := congrArg (e.hom.app S) hz
  rw [Scheme.Modules.Hom.app_smul,map_zero,ht] at hz'
  have hr := ProjTwist.polynomialSection_smul_eq_zero _ 1 (a:=degreeOne E r A (sectionValue v A.val.val)) hn S (j.app W a) hz'
  let : IsIso (j.app W) := j.isIso_app W (hw.trans (chartRange E r hE A).ge)
  exact (asIso (j.app W)).commRingCatIsoToRingEquiv.injective (hr.trans (map_zero _).symm)

end TruthMines.Core.Geometry.EtaleMotives.VectorSection
