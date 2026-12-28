module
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

private abbrev ppavPosDeck (F:PV→Matrix (Fin 6) (Fin 10) ℂ):Prop :=
  ∀ v:PV,∀ L:LL,F (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*F v

private abbrev ppavNegDeck (F:PV→Matrix (Fin 10) (Fin 6) ℂ):Prop :=
  ∀ v:PV,∀ L:LL,F (v+ppavZCoord L.val)*ppavJ6 L=ppavJE10 L v*F v

private abbrev ppavRawClosed1 {m n:ℕ} (F:Fin 3→PV→Matrix (Fin m) (Fin n) ℂ):Prop :=
  ∀ a b v,ppavRectMatrixD a (F b) v=ppavRectMatrixD b (F a) v

private abbrev ppavRawClosed2 {m n:ℕ} (F:Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ):Prop :=
  ∀ a b c v,ppavRectMatrixD a (F b c) v-ppavRectMatrixD b (F a c) v+
    ppavRectMatrixD c (F a b) v=0

private abbrev ppavRawAlt2 {m n:ℕ} (F:Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ):Prop :=
  (∀ a v,F a a v=0) ∧ ∀ a b v,F a b v= -F b a v

end
end TruthMines.Results.WeakSemiregularityObstruction
