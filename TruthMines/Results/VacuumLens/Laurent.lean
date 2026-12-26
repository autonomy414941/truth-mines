module

public import TruthMines.Results.VacuumLens.Statement.Exterior
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading coefficients for simple real pole sums
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology

theorem spectralRatio (a : ℝ) :
    Tendsto (fun w : ℝ => w/(w-a)) atTop (𝓝 1) := by
  have h : Tendsto (fun w : ℝ => 1-a/w) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := a)).div_atTop (tendsto_id (α := ℝ) (x := atTop))))
  have h' : Tendsto (fun w : ℝ => (1-a/w)⁻¹) atTop (𝓝 1) := by
    simpa using h.inv₀ one_ne_zero
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop a] with w hw ha
  have := sub_pos.mpr ha
  field_simp

theorem spectralTerm {b : ℝ → ℝ} {c : ℝ} (a : ℝ) (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun w => w * (b w / (w-a))) atTop (𝓝 c) := by
  have hx : Tendsto (fun w => w/(w-a) * b w) atTop (𝓝 c) := by
    simpa only [one_mul] using (spectralRatio a).mul hb
  exact hx.congr' (Eventually.of_forall fun w => by ring)

theorem spectralSum {s : Finset ℝ} (p : ℝ → ℝ) {b : ℝ → ℝ → ℝ} {c : ℝ → ℝ}
    (hb : ∀ i ∈ s, Tendsto (b i) atTop (𝓝 (c i))) :
    Tendsto (fun w => w * ∑ i ∈ s, b i w / (w-p i)) atTop (𝓝 (∑ i ∈ s, c i)) := by
  simp only [mul_sum]
  exact tendsto_finsetSum _ fun i hi => spectralTerm _ (hb i hi)

theorem spectralConst (a : ℝ) :
    Tendsto (fun w : ℝ => a/w) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

theorem spectralSquare (t b : ℝ) :
    Tendsto (fun w : ℝ => w*((t-b/w)^2-t^2)) atTop (𝓝 (-2*t*b)) := by
  have h : Tendsto (fun w : ℝ => -2*t*b+b^2/w) atTop (𝓝 (-2*t*b)) := by
    simpa using (tendsto_const_nhds (x := -2*t*b)).add (spectralConst (b^2))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  field_simp
  ring

end TruthMines.Results.VacuumLens
