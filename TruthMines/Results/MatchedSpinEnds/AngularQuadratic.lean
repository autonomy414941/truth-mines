module

public import TruthMines.Results.MatchedSpinEnds.AngularResponse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The reflected spin is separated from the spin in the unreflected plane. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds


variable {m n : ℕ} {A : Law m n} {g : Action m n} {p : Angular n}

def angularQuad (A : Law m n) (p : Angular n) (z : Modes) : ℂ :=
  responseMap A (p.bilinear z z)

lemma symmetrize (A : Law m n) (p : Angular n) (x y : Modes) :
    response A p (x+y) + response A p (x-y) =
      2*response A p x + 2*angularQuad A p y := by
  simp only [response, Angular.eval, angularQuad, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply]
  ring

lemma Natural.response_eq (h : Natural A g) (hp : Intertwines p g)
    (d : ℝ × ℝ) (k j : ℂ) :
    response A p (d,k,j) = angularQuad A p (0,k,j) := by
  have hd := h.response_turn hp (d,0,0)
  have ht := (h.response_turn hp (turn (d,k,j))).trans
    (congrArg Neg.neg (h.response_turn hp (d,k,j)))
  have hq := symmetrize A p (d,0,0) (0,k,j)
  rw [show ((d,0,0) : Modes) + (0,k,j) = (d,k,j) by simp,
    show ((d,0,0) : Modes) - (0,k,j) = (d,-k,-j) by simp] at hq
  simp only [turn, mul_zero, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg] at hd ht
  linear_combination hq / 2 + hd / 2 - ht / 2

lemma Natural.second_difference (h : Natural A g) (hp : Intertwines p g)
    (d₀ d₁ d₂ : ℝ × ℝ) (k j : ℂ) :
    response A p (d₁,k,j) + response A p (d₂,k,-j) =
    2*response A p (d₀,k,0) + 2*response A p (0,0,j) := by
  simp only [h.response_eq hp]
  have he := symmetrize A p (0,k,0) (0,0,j)
  rw [show ((0,k,0) : Modes) + (0,0,j) = (0,k,j) by simp,
    show ((0,k,0) : Modes) - (0,0,j) = (0,k,-j) by simp] at he
  simpa only [h.response_eq hp] using he

end TruthMines.Results.MatchedSpinEnds
