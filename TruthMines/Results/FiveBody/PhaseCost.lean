module

public import TruthMines.Results.FiveBody.NormalizedCell

/-!
# A single measurable occupation cost on the full phase space

Include every labeling, every choice of outer pair and every test.
At each n the same cost is used for all trajectories in the box.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

abbrev Layout (ι : Type*) := (Fin 5 ≃ ι) × Arrangement × Test

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)

def cost (F v : ℝ) (n : ℕ) (a : FullPhase ι) :=
  ∑ l : Layout ι, gridCost hm l.1 l.2.1 F v l.2.2 n a

theorem meas_cost (F v : ℝ) (n : ℕ) : Measurable (cost hm F v n) :=
  Finset.measurable_fun_sum _ fun l _ => meas_grid hm l.1 l.2.1 F v l.2.2 n

theorem cost_decay {F : ℝ} (hF : 0 < F) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n) :
    Tendsto (fun n => ∫⁻ a, cost hm F (v n) n a) atTop (𝓝 0) := by
  let c := ∑ l : Layout ι, factor hm l.1 l.2.1 F l.2.2
  have hc : c ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => factor_finite hm _ _ F _
  have ht := ENNReal.Tendsto.const_mul grid_decay_ennreal (Or.inr hc)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro n
  dsimp only [cost,c]
  rw [lintegral_finsetSum (Finset.univ : Finset (Layout ι)) (fun l _ => meas_grid hm l.1 l.2.1 F (v n) l.2.2 n),Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => grid_bound hm l.1 l.2.1 hF (hv n) l.2.2 n

lemma finite_member {A : Type*} [Fintype A] (f : A → ENNReal) (a : A) :
    f a ≤ ∑ b, f b :=
  Finset.single_le_sum (f := f) (fun _ _ => bot_le) (Finset.mem_univ a)

lemma contribution_le (p : Fin 5 ≃ ι) (e : Arrangement) (F v : ℝ)
    (j : Test) {n : ℕ} (i : Grid n) (a : FullPhase ι) :
    contribution hm p e (gridShell i) F v (scale n) j a ≤ cost hm F v n a := by
  refine le_trans (b := gridCost hm p e F v j n a) ?_ ?_
  · exact Finset.single_le_sum (f := fun b =>
      contribution hm p e (gridShell b) F v (scale n) j a)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  · unfold cost
    exact finite_member (fun l : Layout ι =>
      gridCost hm l.1 l.2.1 F v l.2.2 n a) (p,e,j)

end PhaseChange
end TruthMines.FiveBody
