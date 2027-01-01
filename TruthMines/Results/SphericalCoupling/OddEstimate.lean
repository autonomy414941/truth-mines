module

public import TruthMines.Results.SphericalCoupling.LineRecovery
public import TruthMines.Results.SphericalCoupling.Transfer
public import TruthMines.Results.WeakSlicing.OneScale

/-!
# Uniform cost of recovery in odd codimension
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.PhaseOverlap.Frame
open scoped TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

local notation "S" => sphere (0 : E) 1
local notation "O" => E ≃ₗᵢ[ℝ] E

open TruthMines.WeakSlicing

namespace OddCase

def scalePrice : ℝ := 85000 * 64

lemma scalePrice_pos : 0 < scalePrice := by norm_num [scalePrice]

def price := 6 * rateConstant^2 * scalePrice

lemma price_pos : 0 < price := by
  have := zero_lt_one.trans_le rate_ge
  have := scalePrice_pos
  unfold price
  positivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {n : ℕ} [NeZero d] (A : Slab d n) (ax : Axis A.V A.e)

include ax

lemma single (J : Chart E d) (i : ℕ) {f : Test d} (hf : vanishes f 4)
    {L : ℝ} (hL : 0 < L) (hl : ∀ x y, |f x - f y| ≤ L * dist x y) :
    radialFactor A.Wide (n+1) (scale i) *
      |Chart.difference J μ ν (A.smooth (scale i) f)| ≤
        17 * (2^n * (20000 * √(step (n+1) (scale i)) *
          (5^(2*n+1) * unitVolume A.V * L))) * Chart.score J A.e μ ν := by
  let c := radialFactor A.Wide (n+1) (scale i)
  have hc : 0 < c := radialFactor_pos _ (by omega) (scale_pos i)
  have hv := unitVolume_pos A.V
  have hs : vanishes (c • A.smooth (scale i) f) 5 := by
    intro x hx
    rw [ContinuousMap.smul_apply, A.smooth_vanishes (scale_pos _) hf x
      (by linarith [scale_unit i]),smul_zero]
  have hr := scale_pos i
  have ht : 0 < step (n+1) (scale i) := by unfold step; positivity
  have hu : (n+1:ℕ) * step (n+1) (scale i) ≤ (1:ℝ) := by
    rw [step_eq (by omega)]
    exact pow_le_one₀ hr.le (scale_unit i)
  have b := ax.band hf hL hl
  have he := Chart.superposition J A.e μ ν hs (by positivity)
    (profile_measurable A i f) (fun k => Abel.decay (b k) ht hu)
    (formula A ax b i hf)
  rwa [map_smul,smul_eq_mul,abs_mul,abs_of_pos hc,A.hv] at he

theorem tested (J : Chart E d) :
    Tested A (Chart.difference J μ ν) (scalePrice^(2*n+1+1) * Chart.score J A.e μ ν) := by
  intro i f hf L hL h
  have hp := radialFactor_pos A.Wide (by omega : 0 < n+1) (scale_pos i)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ (scale i ^ _)]
  refine (mul_le_mul_of_nonneg_left (single μ ν A ax J i hf hL h)
    (pow_nonneg (scale_pos _).le _)).trans ?_
  have hd := Chart.score_nn J A.e μ ν
  have he : (85000:ℝ) ≤ 85000^(2*n+1+1) :=
    le_self_pow₀ (by norm_num) (by omega)
  have h' := mul_le_mul he (A.normalize (scale_pos i)) (by
    have := unitVolume_pos A.V
    have := scale_pos i
    positivity) (by positivity)
  have h'' := mul_le_mul_of_nonneg_right h' (mul_nonneg hL.le hd)
  rw [scalePrice,mul_pow (85000:ℝ)]
  convert h'' using 1 <;> ring

theorem allows (B : Profile (2*n+1)) (hb : 0 < B.budget) :
    Chart.Allows μ ν A.averages (2*n+1) (B.gauge hb) A.e
      (price^(2*n+1+1) * B.budget) := by
  intro J F N
  have hs := scalePrice_pos
  have hd := Chart.score_nn J A.e μ ν
  refine (bound A B hb F (by positivity) (tested μ ν A ax J) N).trans ?_
  have hp := zero_le_one.trans rate_ge
  have hc : 6 * rateConstant^(2*n+1+2) ≤ (6 * rateConstant^2)^(2*n+1+1) := by
    rw [mul_pow,← pow_mul]
    exact mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ rate_ge (by omega)) (by positivity) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hc (show
    0 ≤ scalePrice^(2*n+1+1) * Chart.score J A.e μ ν * B.budget by positivity)
  rw [price,mul_pow (6 * rateConstant^2)]
  convert hm using 1 <;> ring

end OddCase

end TruthMines.SphericalCoupling
