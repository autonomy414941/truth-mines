/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ConormalFormNaturality
public import TruthMines.Core.Geometry.EtaleMotives.VectorSubbundleUniversal
public import TruthMines.Core.Geometry.EtaleMotives.BundleQuotientKernelRank

/-! # The actual subbundle embedding in an excess square
For a Cartesian square of regular immersions, the cone inclusion occurring
in refined Gysin is exactly the inclusion of normal bundles dual to the
surjection on actual conormal sheaves. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
open Projectivization VectorTotalSpace VectorTotalSpace.Universal
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
local notation "J" => I.comap f
local notation "uZ" => centerMap f I
local notation "pj" => normalConeToCenter (J)
variable (r : ℕ) (h : LocallyRegularSequence I r)
local notation "fr" => locallyFree_conormal I r h
local notation "vbt" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=uZ) (fr)
local notation "pult" => pulledFrames f I r h

@[reassoc] theorem coneBundleIso_toTotal :
    (pulledConeIsoBundle f I r h).hom ≫ vbt =
      pullback.snd (uZ) (normalConeToCenter I) ≫ regularConeMap I r h := by
  unfold pulledConeIsoBundle
  change (_ ≫ _) ≫ _ = _
  rw [Category.assoc,Iso.symm_hom,
    (VectorTotalSpace.ChangeBase.isPullback (f:=uZ) (fr)).flip.isoPullback_inv_snd]
  exact pullback.lift_snd ..

@[reassoc] theorem refinedConeEmbedding_original :
    refinedConeEmbedding f I r h ≫ vbt = coneMap f I ≫ regularConeMap I r h := by
  rw [refinedConeEmbedding,Category.assoc,coneBundleIso_toTotal,←Category.assoc,coneCenterComparison_cone]

set_option maxHeartbeats 750000 in
/-- On every test, regular or not, the defining embedding represents the pullback
of the intrinsic initial form by the epimorphism on conormal sheaves. -/
theorem refinedConeEmbedding_form :
    restrictForm (pult) (refinedConeEmbedding f I r h) (refinedConeEmbedding_over f I r h) =
      pullConormal f I ≫ conormalInitialForm (J) := by
  let a := refinedConeEmbedding f I r h
  let u := centerMap f I
  let c := coneMap f I
  let v := regularConeMap I r h
  let φ := conormalInitialForm I
  have hc : (c ≫ v) ≫ bundleProjection I r h = pj ≫ u :=
    (Category.assoc ..).trans ((congrArg (c ≫ ·) (regularConeMap_over I r h)).trans (coneMap_center f I))
  have ha : (a ≫ vbt) ≫ bundleProjection I r h = pj ≫ u :=
    (congrArg (· ≫ bundleProjection I r h) (refinedConeEmbedding_original f I r h)).trans hc
  have w : restrictForm (fr) (a ≫ vbt) ha = restrictForm (fr) (c ≫ v) hc :=
    restrictForm_congr (fr) (refinedConeEmbedding_original f I r h) ha hc
  have i : restrictForm (fr) v (regularConeMap_over I r h) = φ := regularConeMap_form I r h
  have b := restrictForm_baseChange_over u (fr) a (refinedConeEmbedding_over f I r h)
  have cEq := restrictForm_test_over (fr) v (regularConeMap_over I r h) c (coneMap_center f I)
  rw [i] at cEq
  have eq := b.symm.trans (w.trans (cEq.trans (conormalForm_natural f I).symm))
  exact baseAdjoint_injective u (pj) eq

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
