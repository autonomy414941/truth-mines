module

public import TruthMines.Results.Witsenhausen.Deficit
public import TruthMines.Results.Witsenhausen.Window

/-!
# Converse for arbitrary policies

Discretization enters only in choosing source labels for the pair
comparison. Averaging over translations covers the entire source.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace TruthMines.Results.Witsenhausen

lemma cost_lower {σ a D : ℝ} (hs : 0 < σ) (ha : 0 < a) (hD : 1 ≤ D)
    (hscale : a ≤ D * exp (-(D^2) / 8))
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ENNReal.ofReal (a * (D^2 / 12 - 11 - D^3 / (12*σ))) ≤ cost a σ f g := by
  by_cases hn : D^2 / 12 - 11 - D^3 / (12*σ) ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le hn)]
    exact bot_le
  have hd : 0 < D := by linarith
  let n := ⌈D⌉₊
  let h := D / n
  have hnD : D ≤ (n : ℝ) := Nat.le_ceil D
  have hn0 := hd.trans_le hnD
  have heq : D = n * h := by unfold h; field_simp
  have hh : 0 < h := by unfold h; positivity
  have hh1 : h ≤ 1 := (div_le_one hn0).mpr hnD
  have ht : 0 ≤ (D^2 - h^2) / 12 - 10 := by
    have := show 0 ≤ D^3 / (12*σ) by positivity
    nlinarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (window_transfer hs hn0 hh.le heq (mul_nonneg ha.le ht) (loss_measurable a hf hg)
      (fun x => sum_loss_lower hn0 hD ha hscale heq x f hg))
  rw [mul_left_comm (1 - D / σ) a]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have h₁ : D^2/12 - 11 ≤ (D^2 - h^2)/12 - 10 := by nlinarith
  have h₂ : (D^2 - h^2)/12 - 10 ≤ D^2/12 := by nlinarith [sq_nonneg h]
  rw [show D^3/(12*σ) = D/σ * (D^2/12) by ring]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (div_nonneg hd.le hs.le)]

end TruthMines.Results.Witsenhausen
