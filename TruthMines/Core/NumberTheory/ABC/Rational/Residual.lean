-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ABC.Rational.Directions
import TruthMines.Core.NumberTheory.ABC.Count.PullBounds
import TruthMines.Core.NumberTheory.ABC.Rational.Agreement
import TruthMines.Core.NumberTheory.ABC.Rational.ResidualBounds
import TruthMines.Core.NumberTheory.ABC.Witt.Expand

public section

namespace TruthMines.Core.NumberTheory.ABC.Rational

open MvPolynomial TruthMines.Core.NumberTheory.ABC.Witt TruthMines.Core.NumberTheory.ABC.Count Vanishing Representatives

/-- Estimate on the increment used to correct any discrepancy in the
addition relation: we assume the relation at the point, not a polynomial
identity. -/
private theorem low_inc {p s : ℕ} [Fact p.Prime]
    {σ : Type} {E : ℕ} (F : Form σ E) (ℓ : Fin 3)
    (z : σ → ℤ) (h : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2)) :
    WLow (wt p) 1 (W.map (shift (p := p) (fun i => z i))
      (digitW p s (discrepancy F.a ℓ))) := by
  have hd : eval z (discrepancy F.a ℓ) = 0 := by
    unfold discrepancy
    split <;> simp [h]
  rw [digitW, RingHom.comp_apply]
  apply WLow.expandW_shift
  simpa [hd, Function.comp_def] using
    (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z (discrepancy F.a ℓ)).symm

/-- Transfer from an auxiliary polynomial as in §3 to the residuals
in three directions (§4.5). -/
theorem residual_of_stability (stability : StabilityLemma) :
    ResidualLemma := by
  intro p s _ _ ε ρ h σ ι E T F hp z iStar hz f hf htarget
  refine ⟨common F f, ?_, fun ℓ => ?_⟩
  · rwa [common_eval]
  · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
    exact ⟨rep F ε ρ T f ℓ,
      deg_rep F ℓ hd (hf.2 ℓ).1,
      energy_rep F ℓ hd,
      fun i => jet_rep stability F hp h hf ℓ _ (low_inc F ℓ _ (hz i))⟩

end TruthMines.Core.NumberTheory.ABC.Rational
