module

public import TruthMines.Results.Zolotarev.OrderCost

/-!
# Sharp dimension and order factors up to absolute exponential constants
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

open Examples

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]

lemma moment_inside (h : Inside μ 1) {q : ℝ} (hq : 0 < q) : Moment μ q := by
  have hi := h.int (show Continuous (fun x : Space d => ‖x‖^q) from
    continuous_norm.rpow_const (by intro; exact Or.inr hq.le))
  refine ⟨hi,(integral_mono_ae hi (integrable_const 1) ?_).trans_eq (by simp)⟩
  filter_upwards [h] with x hx using Real.rpow_le_one (norm_nonneg x) hx hq.le

/-- Uniformly over all dimensions and orders the exponential base is the only
slack allowed in the prefactor, even for inputs supported on the unit ball.
The budget in this statement is a single explicit scale depending on p. -/
theorem order_lower (d : ℕ) [NeZero d] {p : ℕ} (hp : 0 < p) :
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Inside μ 1 ∧ Inside ν 1 ∧ Projected μ ν p (Examples.size p) ∧
      ∃ f : Space d → ℝ, Coordinate f p ∧
        ∀ q : ℝ, 2*p ≤ q → Moment μ q ∧ Moment ν q ∧
          (1 / (2 * Real.exp 1) * √d)^p / p.factorial *
            (p.factorial * Examples.size p * (q/(q-p))) ^ (2*p / (2*p + d : ℝ)) ≤
            |gap μ ν f| := by
  obtain ⟨U,hl,hr,hd,f,hf,he⟩ := example_pair d hp
  refine ⟨U.l.μ,U.r.μ,U.l.prob,U.r.prob,hl,hr,hd,f,hf,fun q hq => ?_⟩
  have hq' := lt_of_lt_of_le (by positivity : 0 < 2*(p:ℝ)) hq
  exact ⟨moment_inside hl hq',moment_inside hr hq',
    (Examples.normalize hp hq d).trans (he.ge.trans (le_abs_self _))⟩

end TruthMines.Zolotarev
