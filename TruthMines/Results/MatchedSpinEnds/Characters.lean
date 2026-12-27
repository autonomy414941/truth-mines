module

public import TruthMines.Results.MatchedSpinEnds.CurvatureResponse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Three diagonal weight characters in the spin curvature projection. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ} {A : Law m n} {g : Action m n}

lemma Natural.first_eq (h : Natural A g) (k : Ix) (p : Point m n) :
    correction A k ((first g.e₁ g.o₁).point p) =
      character (first g.e₁ g.o₁) k * correction A k p := by
  apply h.turn₁.lift (by intro i; fin_cases i <;> simp [first])
  · change diff A true 3 k _ 0 + I * diff A true 3 k _ 1 =
      _ * (diff A true 3 k p 0 + I * diff A true 3 k p 1)
    simp only [h.turn₁.diff_eq h.regular, character]
    simp [first, div_eq_mul_inv]
    ring_nf
    simp [I_sq, sub_eq_add_neg]
  · change diff A false 3 k _ 2 + I * diff A false 3 k _ 3 =
      _ * (diff A false 3 k p 2 + I * diff A false 3 k p 3)
    simp only [h.turn₁.diff_eq h.regular, character]
    simp [first, div_eq_mul_inv]
    ring_nf

lemma Natural.second_eq (h : Natural A g) (k : Ix) (p : Point m n) :
    correction A k ((second g.e₂ g.o₂).point p) =
      character (second g.e₂ g.o₂) k * correction A k p := by
  apply h.turn₂.lift (by intro i; fin_cases i <;> simp [second])
  · change diff A true 3 k _ 0 + I * diff A true 3 k _ 1 =
      _ * (diff A true 3 k p 0 + I * diff A true 3 k p 1)
    simp only [h.turn₂.diff_eq h.regular, character]
    simp [second, div_eq_mul_inv]
    ring_nf
  · change diff A false 3 k _ 2 + I * diff A false 3 k _ 3 =
      _ * (diff A false 3 k p 2 + I * diff A false 3 k p 3)
    simp only [h.turn₂.diff_eq h.regular, character]
    simp [second, div_eq_mul_inv]
    ring_nf
    simp [I_sq, sub_eq_add_neg]

lemma Natural.reversal_eq (h : Natural A g) (k : Ix) (p : Point m n) :
    correction A k ((reversal m n).point p) =
      character (reversal m n) k * correction A k p := by
  apply h.parity.lift (by intro i; fin_cases i <;> simp [reversal])
  · change diff A true 3 k _ 0 + I * diff A true 3 k _ 1 =
      _ * (diff A true 3 k p 0 + I * diff A true 3 k p 1)
    simp only [h.parity.diff_eq h.regular, character]
    simp [reversal, div_eq_mul_inv]
    ring_nf
  · change diff A false 3 k _ 2 + I * diff A false 3 k _ 3 =
      _ * (diff A false 3 k p 2 + I * diff A false 3 k p 3)
    simp only [h.parity.diff_eq h.regular, character]
    simp [reversal, div_eq_mul_inv]
    ring_nf


end TruthMines.Results.MatchedSpinEnds
