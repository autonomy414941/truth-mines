module

public import TruthMines.Results.RingSpinHolonomy.SpinCurvature
import Mathlib.Tactic.FinCases

/-! The two signed plane exchanges on the uncorrected weight spaces. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

def response {n : ℕ} (A : Law n) (k : Ix) (p : Test n) : ℂ :=
  entry (delta A p 0 2) k

variable {n : ℕ} {A : Law n}

lemma Natural.delta_swap (h : Natural A) (d : Data) :
    exchangeLift * delta A (bare n d) 0 2 =
      -(delta A (bare n (swapData d)) 0 2 * exchangeLift) := by
  have e := (h.swap d).conjugate h (match_swap n d) 0 2
  simpa [exchange, delta_skew A (bare n (swapData d)) 0 2] using e

lemma Natural.delta_flip (h : Natural A) (d : Data) :
    flipLift * delta A (bare n d) 0 2 = delta A (bare n (flipData d)) 0 2 * flipLift := by
  simpa [bothReflections] using (h.flip d).conjugate h (match_flip n d) 0 2

private lemma swap₀ {F G : EndS} (h : exchangeLift * F = -(G * exchangeLift)) :
    entry F 0 = entry G 0 ∧ entry F 1 = entry G 2 ∧
    entry F 2 = entry G 1 ∧ entry F 3 = entry G 3 := by
  have e (i j : Ix) := congrArg (fun M : EndS => M i j) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [entry, parity, opposite, Matrix.mul_apply, Fin.sum_univ_four, exchangeLift]
      using e 3 0
  · simpa [entry, parity, opposite, Matrix.mul_apply, Fin.sum_univ_four, exchangeLift]
      using congrArg Neg.neg (e 1 1)
  · simpa [entry, parity, opposite, Matrix.mul_apply, Fin.sum_univ_four, exchangeLift]
      using e 2 2
  · simpa [entry, parity, opposite, Matrix.mul_apply, Fin.sum_univ_four, exchangeLift]
      using e 0 3

private lemma flip₀ {F G : EndS} (h : flipLift * F = G * flipLift) :
    entry F 2 = entry G 1 ∧ entry F 1 = entry G 2 := by
  have e (i j : Ix) := congrArg (fun M : EndS => M i j) h
  constructor
  · simpa [entry, parity, opposite, Matrix.mul_apply, Fin.sum_univ_four, flipLift]
      using congrArg Neg.neg (e 2 2)
  · simpa [entry, parity, opposite, Matrix.mul_apply, Fin.sum_univ_four, flipLift]
      using congrArg Neg.neg (e 1 1)

/-- One signed exchange preserves each individual spin weight. -/
theorem Natural.exchange_weight (h : Natural A) (k : Ix) (d : Data) :
    response A k (bare n d) =
    response A k (bare n ((chirality k) • d.1.swap, -d.2.1, d.2.2)) := by
  have p := swap₀ (h.delta_swap d)
  have q := flip₀ (h.delta_flip (swapData d))
  unfold response
  fin_cases k
  · simpa [chirality, swapData] using p.1
  · simpa [chirality, swapData, flipData] using p.2.1.trans q.1
  · simpa [chirality, swapData, flipData] using p.2.2.1.trans q.2
  · simpa [chirality, swapData] using p.2.2.2

end TruthMines.Results.RingSpinHolonomy
