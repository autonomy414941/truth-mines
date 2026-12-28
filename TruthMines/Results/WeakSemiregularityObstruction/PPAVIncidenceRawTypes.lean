module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Actual central matrix form types
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice

private abbrev ppavPosDeck (F:PV→MidMat 6 10):Prop :=
  ∀ v:PV,∀ L:LL,F (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*F v

private abbrev ppavNegDeck (F:PV→MidMat 10 6):Prop :=
  ∀ v:PV,∀ L:LL,F (v+ppavZCoord L.val)*ppavJ6 L=ppavJE10 L v*F v

private abbrev ppavRawClosed1 {m n:ℕ} (F:Fin 3→PV→MidMat m n):Prop :=
  ∀ a b v,ppavRectMatrixD a (F b) v=ppavRectMatrixD b (F a) v

private abbrev ppavRawClosed2 {m n:ℕ} (F:Fin 3→Fin 3→PV→MidMat m n):Prop :=
  ∀ a b c v,ppavRectMatrixD a (F b c) v-ppavRectMatrixD b (F a c) v+
    ppavRectMatrixD c (F a b) v=0

private abbrev ppavRawAlt2 {m n:ℕ} (F:Fin 3→Fin 3→PV→MidMat m n):Prop :=
  (∀ a v,F a a v=0) ∧ ∀ a b v,F a b v= -F b a v

end
end TruthMines.Results.WeakSemiregularityObstruction
