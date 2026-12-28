module

public import TruthMines.Results.FiveBody.CellBound
public import TruthMines.Results.FiveBody.GridDecay

/-!
# Normalizing each weighted occupation test by its volume bound

This distributes an equal integral allowance to every choice of lengths,
with a prefactor depending only on the fixed parameters and the labels.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

def contribution (s : Shell) (F v k : ℝ) (j : Test) (a : FullPhase ι) :=
  ENNReal.ofReal (1 / (k * s.Price F v j)) *
    (cell hm p e s F v j).indicator (fun z => ENNReal.ofReal (weight hm p e v j z)) a

lemma meas_contribution (s : Shell) (F v k : ℝ) (j : Test) :
    Measurable (contribution hm p e s F v k j) :=
  measurable_const.mul ((meas_weight hm p e v j).ennreal_ofReal.indicator
    (meas_cell hm p e s F v j))

lemma contribution_bound {s : Shell} (hs : s.Pos) {F v k : ℝ}
    (hF : 0 < F) (hv : 0 < v) (hk : 0 < k) (j : Test) :
    (∫⁻ a, contribution hm p e s F v k j a) ≤
      factor hm p e F j * ENNReal.ofReal (1/k) := by
  have hp := hs.price hF hv j
  unfold contribution
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator (meas_cell hm p e s F v j)]
  apply (mul_le_mul_right (cell_bound hm p e hs hF hv j) _).trans
  rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity),
    show 1 / (k*s.Price F v j) * s.Price F v j = 1/k by field_simp]

lemma contribution_pays {s : Shell} (hs : s.Pos) {F v k : ℝ}
    (hF : 0 < F) (hv : 0 < v) (hk : 0 < k) {j : Test}
    {a : FullPhase ι} (ha : a ∈ cell hm p e s F v j) {r : ℝ}
    (hr : r * s.Price F v j * k ≤ weight hm p e v j a) :
    ENNReal.ofReal r ≤ contribution hm p e s F v k j a := by
  have hp := hs.price hF hv j
  rw [contribution,indicator_of_mem ha,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm k,← mul_assoc]
  exact hr

def gridCost (F v : ℝ) (j : Test) (n : ℕ) (a : FullPhase ι) :=
  ∑ i : Grid n, contribution hm p e (gridShell i) F v (scale n) j a

lemma meas_grid (F v : ℝ) (j : Test) (n : ℕ) : Measurable (gridCost hm p e F v j n) :=
  Finset.measurable_fun_sum _ fun _ _ => meas_contribution hm p e _ _ _ _ _

lemma grid_bound {F v : ℝ} (hF : 0 < F) (hv : 0 < v) (j : Test) (n : ℕ) :
    (∫⁻ a, gridCost hm p e F v j n a) ≤
      factor hm p e F j * ((Fintype.card (Grid n) : ENNReal) * ENNReal.ofReal (1 / scale n)) := by
  unfold gridCost
  rw [lintegral_finsetSum _ (fun i _ => meas_contribution hm p e (gridShell i) F v (scale n) j)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    contribution_bound hm p e (grid_pos i) hF hv (scale_pos n) j).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]

end PhaseChange
end TruthMines.FiveBody
