module

public import TruthMines.Results.BlackwellFeedback.Width
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Five applications starting at time division

We use thresholds 270, 365, 382, 386 and 387 per thousand.
The logarithm witnesses are upper bounds for the two terms in
the list-size estimate. Each check uses integer arithmetic.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical

open TruthMines.Core.InformationTheory.Grid

theorem lower_two : 0.69314717 ≤ log 2 := by
  have hh := log_lower (n := 2) (d := 1) (x := 693147170) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
  exact hh

private theorem upper_two : log 2 ≤ 0.69314719 := by
  have hh := log_upper (n := 2) (d := 1) (x := 693147190) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
  exact hh

private theorem lower_three : 1.09861227 ≤ log 3 := by
  have hh := log_lower (n := 3) (d := 1) (x := 1098612270) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
  exact hh

private theorem certify {r s : ℝ} (d x y : ℕ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 < d) (hd' : d ≤ 500)
    (hx : upper 1000 (1000-d) x = true) (hy : upper (1000-d) d y = true)
    (hb : TruthMines.Core.InformationTheory.Grid.val x + (d:ℝ)/1000 * TruthMines.Core.InformationTheory.Grid.val y + 0.00005*0.69314719 ≤
        r*(2-(d:ℝ)/1000)*0.69314717)
    (ht : s*(5-(d:ℝ)/1000+0.00000004)*0.69314719 ≤
      3*1.09861227-(2+0.00000001)*0.69314719) : Step r s ((d:ℝ)/1000) := by
  have hp : 0 < (d:ℝ)/1000 := by positivity
  have hq : (d:ℝ)/1000 ≤ 1/2 := by linarith [show (d:ℝ) ≤ 500 by exact_mod_cast hd']
  have hn : d ≤ 1000 := by omega
  have hl := log_upper hx
  have hm := log_upper hy
  rw [Nat.cast_sub hn,Nat.cast_ofNat] at hl hm
  have hz : (1000:ℝ)-d ≠ 0 := by linarith
  have h₀ : 1/(1-(d:ℝ)/1000) = 1000/(1000-(d:ℝ)) := by
    have hu : 1-(d:ℝ)/1000 ≠ 0 := by linarith
    field_simp
  have h₁ : (1-(d:ℝ)/1000)/((d:ℝ)/1000) = (1000-(d:ℝ))/d := by
    have : 0 < (d:ℝ) := by positivity
    field_simp
  refine ⟨hp,hq,?_,?_⟩
  · rw [slope,h₀,h₁]
    have hpos := mul_nonneg hr (by linarith : 0 ≤ 2-(d:ℝ)/1000)
    linarith only [hb,hl,mul_le_mul_of_nonneg_left hm hp.le,upper_two,
      mul_le_mul_of_nonneg_left lower_two hpos]
  · have hpos := mul_nonneg hs (by linarith : 0 ≤ 5-(d:ℝ)/1000+0.00000004)
    linarith only [ht,lower_three,upper_two,mul_le_mul_of_nonneg_left upper_two hpos]

theorem realized : Realized 0.5972 := by
  have a : Realized 0.582 := start.boost 270 (by
    apply certify 270 314710755 994622586 <;> first | decide +kernel | norm_num [TruthMines.Core.InformationTheory.Grid.val,scale])
  have b : Realized 0.594 := a.boost 365 (by
    apply certify 365 454130291 553727656 <;> first | decide +kernel | norm_num [TruthMines.Core.InformationTheory.Grid.val,scale])
  have c : Realized 0.5965 := b.boost 382 (by
    apply certify 382 481266832 481067859 <;> first | decide +kernel | norm_num [TruthMines.Core.InformationTheory.Grid.val,scale])
  have d : Realized 0.597 := c.boost 386 (by
    apply certify 386 487760361 464157569 <;> first | decide +kernel | norm_num [TruthMines.Core.InformationTheory.Grid.val,scale])
  exact d.boost 387 (by
    apply certify 387 489390354 459940253 <;> first | decide +kernel | norm_num [TruthMines.Core.InformationTheory.Grid.val,scale])


end TruthMines.BMC.Feedback
