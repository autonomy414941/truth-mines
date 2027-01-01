/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedConeForm
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSubbundleUniversal
/-! # The genuine subbundle in a square of regular immersions -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open Projectivization VectorTotalSpace VectorTotalSpace.Universal
@[expose] public noncomputable section
universe u
variable {P Q : Scheme.{u}} (a : P ⟶ Q) (A : Q.IdealSheafData) (d : ℕ) (ha : LocallyRegularSequence A d)
  (b : ℕ) (hb : LocallyRegularSequence (A.comap a) b)

/-- The actual closed subbundle associated with the epi on conormal modules. -/
abbrev excessInclusion := @VectorTotalSpace.affineQuotient (A.comap a).subscheme (pulledConormal a A)
  (@conormalModule P (A.comap a)) d b (pulledFrames a A d ha) (@locallyFree_conormal P (A.comap a) b hb)
  (pullConormal a A) (pullConormal_epi a A)

/-- The map in refined Gysin factors through the intrinsic cone isomorphism
by the geometric vector subbundle dual to the conormal quotient. -/
theorem refinedConeEmbedding_eq_subbundle :
    refinedConeEmbedding a A d ha = regularConeMap (A.comap a) b hb ≫ excessInclusion a A d ha b hb := by
  let J := A.comap a
  let hE := pulledFrames a A d ha
  let hF := locallyFree_conormal J b hb
  let q := pullConormal a A
  have : Epi q := pullConormal_epi a A
  let g := regularConeMap J b hb
  let i := affineQuotient hE hF q
  have hg : g ≫ projection (conormalModule J) b hF = normalConeToCenter J := regularConeMap_over J b hb
  have h₀ : i ≫ pulledNormalProjection a A d ha = projection (conormalModule J) b hF :=
    affineQuotient_over hE hF q
  have hp : (g ≫ i) ≫ pulledNormalProjection a A d ha = normalConeToCenter J :=
    (Category.assoc ..).trans ((congrArg (g ≫ ·) h₀).trans hg)
  have hz : restrictForm hF g hg = conormalInitialForm J := regularConeMap_form J b hb
  have z := restrictForm_quotient_over hE hF q g hg
  have z' := z.trans (congrArg (q ≫ ·) hz)
  exact eq_of_restrictForm_eq hE (refinedConeEmbedding_over a A d ha) hp
    ((refinedConeEmbedding_form a A d ha).trans z'.symm)
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
