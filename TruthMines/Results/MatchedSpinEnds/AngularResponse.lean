module

public import TruthMines.Results.MatchedSpinEnds.Statement.Angular
public import TruthMines.Results.MatchedSpinEnds.RayObstruction
import Mathlib.Tactic.Ring

/-! Transformation law of the sixth-order connection term. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds


variable {m n : ℕ} {A : Law m n} {g : Action m n} {p : Angular n}

def responseMap (A : Law m n) : Top n →ₗ[ℝ] ℂ where
  toFun := topResponse A
  map_add' x y := by
    have e : transverse m (x+y) = transverse m x + transverse m y := by
      simp [transverse]
    rw [topResponse, e, map_add]
    rfl
  map_smul' t x := by
    have e : transverse m (t • x) = t • transverse m x := by
      simp [transverse]
    rw [topResponse, e, map_smul]
    rfl

lemma Rotation.on_top (ρ : Rotation m n) (t : ℝ) (z : Top n) :
    ρ.point (t • transverse m z) = t • transverse m (ρ.top z) := by
  ext <;> simp [point, transverse, low, mid, next, top, mul_left_comm]

lemma Natural.top_turn (h : Natural A g) (z : Top n) :
    responseMap A ((second g.e₂ g.o₂).top z) = -responseMap A z := by
  let d := (h.smooth 0).differentiable (by decide)
  apply (scalar_along d 0 (transverse m ((second g.e₂ g.o₂).top z))).unique
  apply (scalar_along d 0 (transverse m z)).neg.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  simp only [zero_add, ← Rotation.on_top, h.second_eq]
  simp [character, second]

def response (A : Law m n) (p : Angular n) (x : Modes) : ℂ :=
  responseMap A (p.eval x)

lemma Natural.response_turn (h : Natural A g) (hp : Intertwines p g) (x : Modes) :
    response A p (turn x) = -response A p x := by
  have e : p.eval (turn x) = (second g.e₂ g.o₂).top (p.eval x) := funext (hp x)
  rw [response, e, h.top_turn]
  rfl

end TruthMines.Results.MatchedSpinEnds
