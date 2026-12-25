module

public import TruthMines.Results.NikodymNeighborhoods.Basic

/-!
# A common slope convergence argument for both constructions
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

structure Control (u : ℕ → Plane → ℝ) (r : ℕ → ℝ) : Prop where
  measurable : ∀ k, Measurable (u k)
  positive : ∀ k, 0 < r k
  zero : Tendsto r atTop (𝓝 0)
  step : ∀ p k, |u (k+1) p - u k p| + r (k+1) ≤ r k

namespace Control

variable {u : ℕ → Plane → ℝ} {r : ℕ → ℝ} (h : Control u r)

include h

theorem tail (p : Plane) {i j : ℕ} (hij : i ≤ j) :
    |u j p - u i p| + r j ≤ r i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    linarith only [ih,h.step p j,abs_sub_le (u (j+1) p) (u j p) (u i p)]

theorem converges (p : Plane) : ∃ a : ℝ, Tendsto (fun k => u k p) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0' r ?_ h.zero
  intro i j hij
  rw [dist_comm, Real.dist_eq]
  linarith only [h.tail p hij,h.positive j]

theorem measurable_limit : Measurable fun p => (h.converges p).choose :=
  measurable_of_tendsto_metrizable h.measurable
    (tendsto_pi_nhds.mpr fun p => (h.converges p).choose_spec)

theorem close (p : Plane) (k : ℕ) :
    |(h.converges p).choose - u k p| ≤ r k := by
  apply le_of_tendsto (((h.converges p).choose_spec.sub_const (u k p)).abs)
  filter_upwards [eventually_ge_atTop k] with j hj
  linarith only [h.tail p hj,h.positive j]

end Control

end TruthMines.Results.NikodymNeighborhoods
