module

public import TruthMines.NegativeSimplex.Cells
public import TruthMines.Quantization.Tarpey

/-!
# First moments and optimal Gaussian quantization
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

open Quantization Finset

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- Squared radius of the optimal Gaussian quantizer with one label per vertex. -/
def radiusSq (ι : Type*) [Fintype ι] [Nonempty ι] := price ι ^ 2 / shape ι

omit [Nontrivial ι] in
private theorem score_int {A : ι → E → ℝ} (h : Partition A)
    (i : ι) (c : ι → E) :
    Integrable (fun x => A i x * score 1 c x i) γ :=
  (h.cell i).weighted ((projection_int _).sub (integrable_const _))

theorem Partition.gain_le {A : ι → E → ℝ} (h : Partition A) :
    ∑ i, gain (A i) ≤ radiusSq ι := by
  classical
  let c := fun i => center (A i)
  have he (i : ι) : (∫ x, A i x * score 1 c x i ∂γ) = gain (A i)/2 := by
    have hi := h.cell i
    unfold score
    simp_rw [mul_sub]
    rw [integral_sub (hi.weighted (projection_int _)) (hi.int.mul_const _),
      integral_mul_const, hi.first_mean, hi.moment_eq, real_inner_smul_right]
    simp only [c, real_inner_self_eq_norm_sq, gain, mass]
    ring
  have hle : (∫ x, ∑ i, A i x * score 1 c x i ∂γ) ≤ value c := by
    refine integral_mono_ae (integrable_finsetSum _ (fun i _ => score_int h i c))
      (peak_int 1 c) ?_
    filter_upwards [h.total] with x hx
    calc
      _ ≤ ∑ i, A i x * peak (score 1 c x) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (peak_ge _ i) ((h.cell i).nonneg x)
      _ = _ := by rw [← sum_mul, hx, one_mul]
  rw [integral_finsetSum _ (fun i _ => score_int h i c)] at hle
  simp_rw [he] at hle
  rw [← sum_div] at hle
  have hu := hle.trans (value_le c)
  rw [optimum, show price ι ^ 2 / (2 * shape ι) = radiusSq ι/2 by unfold radiusSq; ring] at hu
  linarith
