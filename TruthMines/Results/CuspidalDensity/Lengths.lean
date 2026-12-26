module

public import TruthMines.Results.CuspidalDensity.Exponents
public import TruthMines.Results.CuspidalDensity.Absorb
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniformity in the family, the abscissa and the two conductor exponents -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open Filter

variable {A σ₀ ε η δ σ T p e H : ℝ} {M k : ℕ}

namespace Margin

variable (h : Margin A σ₀ ε η δ) (r : Params A σ₀ p e σ)
include h r

theorem length_detector (hT : 1 ≤ T)
    (ht : 4 * detectorConstant δ k ≤ T ^ saving η σ₀) :
    detectorConstant δ k * (T ^ yExp p e σ η) ^ (δ - σ) *
      T ^ xExp p σ η * T ^ (e / 2 + 2 * δ) ≤ 1 / 4 := by
  have ht' : 0 < T := by linarith
  rw [← Real.rpow_mul ht'.le]
  have hp := Real.rpow_le_rpow_of_exponent_le hT (h.detect_exp r)
  rw [Real.rpow_zero, Real.rpow_add ht', Real.rpow_add ht', Real.rpow_add ht'] at hp
  have hx := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ T ^ (yExp p e σ η * (δ - σ)) * T ^ xExp p σ η * T ^ (e / 2 + 2 * δ)
      by positivity)
  linarith only [hx, hp]

theorem length_pair (hT : 1 ≤ T) (ht : 8 * pairError δ k ≤ T ^ saving η σ₀) :
    T ^ δ * err (T ^ xExp p σ η) T p δ σ k ≤ 1 / 8 := by
  have ht' : 0 < T := by linarith
  rw [err, ← Real.rpow_mul ht'.le]
  have hp := Real.rpow_le_rpow_of_exponent_le hT (h.pair_exp r)
  rw [Real.rpow_zero, Real.rpow_add ht', Real.rpow_add ht', Real.rpow_add ht'] at hp
  have hx := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ T ^ δ * T ^ (xExp p σ η * (δ - (2 * σ - 1 - δ))) * T ^ (p + δ)
      by positivity)
  linarith only [hx, hp]

theorem length_main (hT : 1 ≤ T)
    (ht : 8 * pairPole δ k * crowdFactor A δ M ≤ T ^ saving η σ₀) :
    8 * T ^ δ * mainTerm (T ^ yExp p e σ η) T A δ σ M k ≤ T ^ (finalExp p e σ + ε) := by
  have ht' : 0 < T := by linarith
  rw [mainTerm, ← Real.rpow_mul ht'.le]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hT (h.main_exp r))
  rw [Real.rpow_add ht', Real.rpow_add ht', show T ^ (3 * δ) = (T ^ δ) ^ 3 by
    rw [show 3 * δ = δ + δ + δ by ring, Real.rpow_add ht', Real.rpow_add ht']
    ring]
  have hx := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (T ^ δ) ^ 3 * T ^ (yExp p e σ η * (1 - (2 * σ - 1 - δ))) by positivity)
  linarith only [hx]

end Margin

theorem uniform_density : Claim.cuspidalDensity := by
  intro A σ₀ ε hA hσ hε
  obtain ⟨η,δ,h⟩ := make_margin hA hσ hε
  refine ⟨δ, h.pos, h.le, ?_⟩
  intro M
  let k := M + 3
  have hv := tendsto_rpow_atTop h.save_pos
  have hx := tendsto_rpow_atTop h.positive
  filter_upwards [eventually_ge_atTop (1:ℝ), hx.eventually (eventually_ge_atTop (4 * (k:ℝ))),
    hv.eventually (eventually_ge_atTop (4 * detectorConstant δ k)),
    hv.eventually (eventually_ge_atTop (8 * pairError δ k)),
    hv.eventually (eventually_ge_atTop (8 * pairPole δ k * crowdFactor A δ M))]
    with T hT ht1 ht2 ht3 ht4
  intro ι B p e H hp hp' he he' _ hB σ hσ₀ hσ' S hS
  have r : Params A σ₀ p e σ := ⟨hp,hp',he,he',hσ₀,hσ'⟩
  obtain ⟨h1,h2,_⟩ := h.length_bounds r
  have hX := Real.one_le_rpow hT (h.positive.le.trans h1)
  have hXY := Real.rpow_le_rpow_of_exponent_le hT h2
  have hXk := ht1.trans (Real.rpow_le_rpow_of_exponent_le hT h1)
  exact (density_criterion hB hT he he' h.pos h.quarter (le_refl k) hX hXY
    (by linarith [h.gap_le, Margin.width r]) hS hXk (h.length_detector r hT ht2)
    (h.length_pair r hT ht3)).trans (h.length_main r hT ht4)

end TruthMines.Results.CuspidalDensity
