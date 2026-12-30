module

public import TruthMines.Results.SphericalCoupling.Hyperplanes
public import TruthMines.Results.SphericalCoupling.Transfer

/-!
# Uniform cost of recovery in even codimension
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.PhaseOverlap.Frame
open scoped TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

local notation "S" => sphere (0 : E) 1
local notation "O" => E ≃ₗᵢ[ℝ] E

open TruthMines.EvenSlicing.Slice

namespace EvenCase

def price := 17 * 360 * 5 * (2 * localCost)

lemma price_pos : 0 < price := by
  have := localCost_pos
  unfold price
  positivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {j : ℕ} [NeZero d] (A : Slice d j) {e : Space d}

theorem allows (a : Axis A.V e) :
    Chart.Allows μ ν A.averages (2*j) (monomial (2*j)) e (price^(2*j+1)) := by
  intro T F N
  let L := (2*localCost)^(2*j+1) / unitVolume A.V
  have hv := unitVolume_pos A.V
  have hc := localCost_pos
  have hl : 0 < L := by unfold L; positivity
  have hk (x y : Space d) :
      |kernel A F N x - kernel A F N y| ≤ L * dist x y := by
    rw [show L = _ from rfl, div_mul_eq_mul_div, le_div_iff₀ hv,mul_comm]
    exact kernel_lip A F N x y
  have hd := a.band (support A F N) hl hk
  have hf : vanishes (recovery A.averages F N) 5 :=
    fun x hx => recovery_vanishes A.averages F N _ (by linarith)
  refine (le_abs_self _).trans ((Chart.superposition T e μ ν hf (by positivity)
    (layer_cont A.V e (kernel A F N)).measurable (fun k => (hd k).decay)
    (fun y => (recover A F N y).trans (a.fiber_layer (support A F N) y))).trans ?_)
  · refine mul_le_mul_of_nonneg_right ?_ (Chart.score_nn ..)
    unfold L
    rw [A.hv,mul_assoc _ (unitVolume _),mul_div_cancel₀ _ hv.ne',price,mul_pow (17*360*5:ℝ),
      mul_pow (17*360:ℝ),pow_succ 5]
    have he : (17*360:ℝ) ≤ (17*360)^(2*j+1) := le_self_pow₀ (by norm_num : (1:ℝ) ≤ 17*360) (Nat.succ_ne_zero (2*j))
    linarith only [mul_le_mul_of_nonneg_right he
      (show 0 ≤ (5:ℝ)^(2*j)*(2*localCost)^(2*j+1) by positivity),
      show 0 ≤ (17*360:ℝ)^(2*j+1)*5^(2*j)*(2*localCost)^(2*j+1) by positivity]

end EvenCase

end TruthMines.SphericalCoupling
