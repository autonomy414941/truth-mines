module

public import TruthMines.Results.VacuumCurvatureContinuation.Statement
public import TruthMines.Results.VacuumCumulativeContinuation.Bridge
public import TruthMines.Results.VacuumShrinkingEndContinuation.RankedBianchi

/-! # Observer norm and the vacuum chart dictionary -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation

lemma pair_eq (H : Idx → Idx → ℝ) {r : ℕ} (A B : GenTensorVal4 r) :
    pair H A B = genMatrixInner4 H A B := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pair, genMatrixInner4]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg _ (ih _ _)

lemma size_eq (g : Tensor) (E : Tetrad) (p : V) :
    size g E p = genObserverNorm4 g p (E p 0) (iteratedCovRiemannGen4 g 0 p) := by
  unfold size
  dsimp only
  rw [pair_eq]
  rfl

end TruthMines.Results.VacuumCurvatureContinuation
