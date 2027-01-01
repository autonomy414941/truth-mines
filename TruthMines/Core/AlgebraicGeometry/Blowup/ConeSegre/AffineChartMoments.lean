/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletionFiniteOpen
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ZeroSectionMoments

/-! # The affine-chart moment formula is invariant under change of coordinates
The two finite charts differ only by an actual vector-total-space isomorphism
over the base. Pullback by this isomorphism acts trivially on base pullbacks. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives ProjectiveSpace Projectivization Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (r : ℕ) (he : HasLocalFrames E r)
  {K : Type u} [Field K] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "F" => (Scheme.Modules.pullback f).obj E
local notation "hf" => HasLocalFrames.pullback f he
local notation "A" => VectorTotalSpace.augmented F
local notation "ha" => VectorTotalSpace.augmented_hasLocalFrames F r hf
local notation "π" => VectorTotalSpace.completionProjection F r hf
local notation "M" => twist A (r+1) ha 1
local notation "H" => isPolarizedBundle A r ha s
local notation "hM" => IsPolarizedBundle.rankOne r K π s M H
local notation "q" => VectorTotalSpace.projection F r hf
local notation "o" => VectorTotalSpace.affineEmbedding F r hf
local notation "u" => pulledFiniteOpen f E r he
local notation "a" => (finiteOpenReindex f E r he).hom
local notation "T" => Graded.cap (π ≫ s) hM
local notation "P" => Graded.push π s (π ≫ s) rfl
local notation "C" => chowChernFamily F s r hf
/-- A projective class restricted to the actual pulled finite chart is the
normal-bundle pullback of its signed Chern-weighted hyperplane moments. -/
theorem signedCompletionMoments_pulled :
    letI : Y.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
    letI := noetherianOverField s
    letI : IsProper π := ((H).proper_flat _ _ _ _ _).1
    letI : Flat π := ((H).proper_flat _ _ _ _ _).2
    letI := noetherianOverField (π ≫ s)
    letI := noetherianOverField (q ≫ s)
    let eu : u ≫ π ≫ s = q ≫ s := (Category.assoc ..).symm.trans (pulledFiniteOpen_base f E r he =≫ s)
    ∀ y : fieldChowFamily (π ≫ s), Graded.restrict u (π ≫ s) (q ≫ s) eu y =
      Graded.pull q s (q ≫ s) rfl (VectorTotalSpace.pureFibers F r hf)
        (∑ i : Fin (r+1), ((-1:ℤ)^i.val) • C i.val (P (Columns.rep T (r-i.val) y))) := by
  classical
  let : Y.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let := noetherianOverField s
  let : IsProper π := ((H).proper_flat _ _ _ _ _).1
  let : Flat π := ((H).proper_flat _ _ _ _ _).2
  let := noetherianOverField (π ≫ s)
  let := noetherianOverField (q ≫ s)
  intro _ y
  have eo := VectorTotalSpace.affineEmbedding_over F r hf =≫ s
  have ea := finiteOpenReindex_base f E r he =≫ s
  have eu := pulledFiniteOpen_base f E r he =≫ s
  simp only [Category.assoc] at eo ea eu
  let R := Graded.restrict a (q ≫ s) (q ≫ s) ea
  have hop : R (Graded.restrict o (π ≫ s) (q ≫ s) eo y) = Graded.restrict u (π ≫ s) (q ≫ s) eu y := by
    dsimp only [R,Graded.restrict]
    rw [Graded.pull_comp]
    simp only [finiteOpenReindex_embedding]
  rw [←hop,signedCompletionMoments_affine F r hf s y]
  exact VectorTotalSpace.restrict_chow_bundle_pull a q q (finiteOpenReindex_base f E r he) s
    (VectorTotalSpace.pureFibers F r hf) (VectorTotalSpace.pureFibers F r hf) _
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
