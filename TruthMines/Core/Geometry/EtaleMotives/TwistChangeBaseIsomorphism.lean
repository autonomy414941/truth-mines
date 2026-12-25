/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.TwistChangeBaseComparison
public import TruthMines.Core.Geometry.EtaleMotives.PolarizationAdjunction

/-! # Arbitrary base change preserves the genuine Grothendieck twist

The chart adjoints of the global map are identified with compositions of
the target twist restriction and the affine homogeneous-fraction pullback.
Consequently no line pulled from the base can enter the comparison.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.ChangeBase
open Relative
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  [IsAffineHom (pullback.diagonal (terminal.from Y))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

instance isIso_twistPullback (n : ℕ) : IsIso (twistPullback f E d h n) := by
  apply ChartDescent.iso_of_chartPullbacks _ (fun A : Pair f E d ↦ chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed)
    (pairSourceCover f E d h)
  intro A
  let a := A.chartMap
  let i := chartIn E d h A.target
  let j := chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed
  let γ := map f E d h
  let u := ProjTwist.mapBeforePullback A.graded A.irrelevant n
  let t := limit.π (twistDiagram E d h n) (op A.target)
  let z := limit.π (twistDiagram ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n) (op A.framed)
  let q := twistBeforePullback f E d h n
  let adI := Scheme.Modules.pullbackPushforwardAdjunction i
  let adA := Scheme.Modules.pullbackPushforwardAdjunction a
  let adJ := Scheme.Modules.pullbackPushforwardAdjunction j
  let adG := Scheme.Modules.pullbackPushforwardAdjunction γ
  have it : IsIso ((adI.homEquiv _ _).symm t) :=
    (ChartDescent.isIso_chartAdjoint_iff i t).mpr (fun W hw ↦ chartProjection_isIsoOn E d h n A.target W hw)
  have ia : IsIso ((adA.homEquiv _ _).symm u) :=
    isIso_mapPullback_fromSymmetric (sectionRing E d A.target) (sectionModule E d A.target)
      A.graded A.irrelevant n
  have iz : IsIso ((adJ.homEquiv _ _).symm z) :=
    (ChartDescent.isIso_chartAdjoint_iff j z).mpr (fun W hw ↦ chartProjection_isIsoOn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n A.framed W hw)
  let e : a ≫ i = j ≫ γ := (map_on_chart f E d h A).symm
  let w := Scheme.Modules.pushforwardComp a i ≪≫ Scheme.Modules.pushforwardCongr e ≪≫
    (Scheme.Modules.pushforwardComp j γ).symm
  let v := t ≫ (Scheme.Modules.pushforward i).map u
  have iv : IsIso (((adI.comp adA).homEquiv _ _).symm v) := by
    rw [show v = _ from rfl,ChartDescent.doubleAdjoint]; infer_instance
  have hw : v ≫ w.hom.app _ = q ≫ (Scheme.Modules.pushforward γ).map z := by
    rw [show q ≫ (Scheme.Modules.pushforward γ).map z = _ from twistBeforePullback_component f E d h n A]
    simp only [v,w,Iso.trans_hom,NatTrans.comp_app,Iso.symm_hom,Category.assoc,valueOnPair,ProjTwist.pushedMap]
  have H := ChartDescent.transportedAdjointIso (adI.comp adA) (adG.comp adJ) w v
  rw [hw,ChartDescent.doubleAdjoint] at H
  exact IsIso.of_isIso_comp_right ((Scheme.Modules.pullback j).map (twistPullback f E d h n))
    ((adJ.homEquiv _ _).symm z)

/-- The actual fiber-square morphism identifies every nonnegative relative twist. -/
def twistIso (n : ℕ) :
    (Scheme.Modules.pullback (map f E d h)).obj (twist E d h n) ≅ twist ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n :=
  asIso (twistPullback f E d h n)

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.ChangeBase
