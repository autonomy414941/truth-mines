/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.TwistChangeBaseFractions
public import TruthMines.Core.Geometry.EtaleMotives.TwistDiagramBaseChange
public import TruthMines.Core.Geometry.EtaleMotives.TwistLimitComparison

/-! # Gluing the comparison of the actual projective twists under base change -/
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

/-- The genuine map between the two reindexed projective twist diagrams. -/
def pairComparison (n : ℕ) :=
  ProjTwist.diagramChange
    (fun U : FramedAffine E d ↦ SymmetricAlgebra (sectionRing E d U) (sectionModule E d U))
    (fun U ↦ Submodule (sectionRing E d U) (SymmetricAlgebra (sectionRing E d U) (sectionModule E d U)))
    (fun U ↦ gradedPiece (sectionRing E d U) (sectionModule E d U))
    (fun k ↦ chartGraded E d k) (fun k ↦ chartIrrelevant E d k)
    (chartIn E d h) (fun k ↦ chartOver E d h k)
    (chart_id E d) (fun a b ↦ chart_comp E d a b)
    (fun U : FramedAffine ((Scheme.Modules.pullback f).obj E) d ↦ SymmetricAlgebra (sectionRing ((Scheme.Modules.pullback f).obj E) d U) (sectionModule ((Scheme.Modules.pullback f).obj E) d U))
    (fun U ↦ Submodule (sectionRing ((Scheme.Modules.pullback f).obj E) d U) (SymmetricAlgebra (sectionRing ((Scheme.Modules.pullback f).obj E) d U) (sectionModule ((Scheme.Modules.pullback f).obj E) d U)))
    (fun U ↦ gradedPiece (sectionRing ((Scheme.Modules.pullback f).obj E) d U) (sectionModule ((Scheme.Modules.pullback f).obj E) d U))
    (fun k ↦ chartGraded ((Scheme.Modules.pullback f).obj E) d k) (fun k ↦ chartIrrelevant ((Scheme.Modules.pullback f).obj E) d k)
    (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)) (fun k ↦ chartOver ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) k)
    (chart_id ((Scheme.Modules.pullback f).obj E) d) (fun a b ↦ chart_comp ((Scheme.Modules.pullback f).obj E) d a b)
    (targetIndex f E d) (sourceIndex f E d) (map f E d h)
    (fun A ↦ A.graded) (fun A ↦ A.irrelevant) (fun A ↦ (map_on_chart f E d h A).symm)
    (fun v ↦ Pair.graded_refine (leOfHom v)) n

theorem pairComparison_app (n : ℕ) (A : Pair f E d) :
    (pairComparison f E d h n).app (op A) = valueOnPair f E d h n A ≫
      (Scheme.Modules.pushforwardComp (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed) (map f E d h)).inv.app _ := by
  simp only [pairComparison, ProjTwist.diagramChange_app, valueOnPair]
  rfl

/-- The comparison from the target twist to the direct image of the true
source twist. -/
def twistBeforePullback (n : ℕ) : twist E d h n ⟶
    (Scheme.Modules.pushforward (map f E d h)).obj (twist ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n) :=
  letI := (Scheme.Modules.pullbackPushforwardAdjunction (map f E d h)).isRightAdjoint
  letI : IsIso (limit.pre (twistDiagram ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n) (sourceIndex f E d).op) := toPairLimit_isIso f E d h n
  ChartDescent.mapRefinedLimits (twistDiagram E d h n) (twistDiagram ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n) (targetIndex f E d).op (sourceIndex f E d).op (Scheme.Modules.pushforward (map f E d h)) (pairComparison f E d h n)

@[reassoc] theorem twistBeforePullback_component (n : ℕ) (A : Pair f E d) :
    twistBeforePullback f E d h n ≫ (Scheme.Modules.pushforward (map f E d h)).map
      (limit.π (twistDiagram ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n) (op A.framed)) =
    limit.π (twistDiagram E d h n) (op A.target) ≫ valueOnPair f E d h n A ≫
      (Scheme.Modules.pushforwardComp (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed) (map f E d h)).inv.app _ := by
  letI := (Scheme.Modules.pullbackPushforwardAdjunction (map f E d h)).isRightAdjoint
  letI : IsIso (limit.pre (twistDiagram ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n) (sourceIndex f E d).op) := toPairLimit_isIso f E d h n
  exact (ChartDescent.mapRefinedLimits_π (twistDiagram E d h n) (twistDiagram ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n) (targetIndex f E d).op (sourceIndex f E d).op (Scheme.Modules.pushforward (map f E d h)) (pairComparison f E d h n) (op A)).trans
    (congrArg (limit.π (twistDiagram E d h n) (op A.target) ≫ ·) (pairComparison_app f E d h n A))

def twistPullback (n : ℕ) : (Scheme.Modules.pullback (map f E d h)).obj (twist E d h n) ⟶
    twist ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (map f E d h)).homEquiv _ _).symm (twistBeforePullback f E d h n)

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.ChangeBase
