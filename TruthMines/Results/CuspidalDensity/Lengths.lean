module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.Exponents
public import TruthMines.Results.CuspidalDensity.Absorb
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The mixed moment contributes only the conductor exponent of the target -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (intBound)

open Finset Complex
open scoped ComplexConjugate

open Filter TruthMines.Results.HybridDensity

variable {A σ₀ ε η δ σ T p e H : ℝ} {M k : ℕ}

def commonFactor (δ : ℝ) (k : ℕ) : ℝ :=
  (intBound * (decay δ k / δ) * (6 * intBound / δ))^2 * (2 ^ k : ℝ)^2

private theorem power_sq (ht : 0 < T) (u : ℝ) :
    (T ^ u) ^ 2 = T ^ (2 * u) := by rw [sq, ← Real.rpow_add ht, two_mul]

private theorem collect (ht : 0 < T) (y : ℝ) :
    shiftCost (T ^ y) T e δ σ k * invEnergy (T ^ y) T δ k =
    commonFactor δ k * T ^ (2 * (y * (1/2-σ)) + 2 * (e/2*δ+δ) + y * (3*δ) + δ) := by
  rw [shiftCost, factor, invEnergy, commonFactor, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
    Real.rpow_add ht (2 * (y * (1/2-σ)) + 2 * (e/2*δ+δ) + y * (3*δ)) δ,
    Real.rpow_add ht (2 * (y * (1/2-σ)) + 2 * (e/2*δ+δ)) (y * (3*δ)),
    Real.rpow_add ht (2 * (y * (1/2-σ))) (2 * (e/2*δ+δ)), ← power_sq ht, ← power_sq ht]
  ring

private theorem compare_powers (hT : 1 ≤ T) {u v c D : ℝ}
    (hc : 16 * D ≤ T ^ c) (hu : c + u ≤ v) :
    D * T ^ u ≤ T ^ v / 16 := by
  have hp : 0 < T := by linarith
  have hh := Real.rpow_le_rpow_of_exponent_le hT hu
  rw [Real.rpow_add hp] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hc (show 0 ≤ T ^ u by positivity)]

namespace Margin

variable (h : Margin A σ₀ ε η δ) (r : Params A σ₀ p e σ)
include h r

theorem length_pair (hT : 1 ≤ T) (ht : 16 * pairError δ k ≤ T ^ saving η σ₀) :
    T ^ δ * err (T ^ xExp p σ η) T p δ σ k ≤ 1 / 16 := by
  have ht' : 0 < T := by linarith
  let x := xExp p σ η
  have hi : saving η σ₀ + (δ + x * (δ - (2 * σ - 1 - δ)) + (p + δ)) ≤ 0 := by
    simpa only [x,add_assoc] using h.pair_exp r
  have hh := compare_powers hT ht hi
  rw [Real.rpow_zero, Real.rpow_add ht', Real.rpow_add ht'] at hh
  rw [err, ← Real.rpow_mul ht'.le]
  refine le_trans ?_ hh
  exact le_of_eq (by unfold x; ring)

theorem length_main (hT : 1 ≤ T)
    (ht : 16 * (pairPole δ k * crowdFactor A δ M) ≤ T ^ saving η σ₀) :
    T ^ δ * mainTerm (T ^ yExp p e σ η δ) T A δ σ M k ≤ T ^ (finalExp p e σ + ε) / 16 := by
  have ht' : 0 < T := by linarith
  let y := yExp p e σ η δ
  have hi : saving η σ₀ + (3*δ + y * (1 - (2 * σ - 1 - δ))) ≤ finalExp p e σ + ε := by
    simpa only [y,add_assoc] using h.main_exp r
  have hh := compare_powers hT ht hi
  rw [Real.rpow_add ht', show T ^ (3 * δ) = (T ^ δ) ^ 3 by
    rw [show 3 * δ = δ + δ + δ by ring, Real.rpow_add ht', Real.rpow_add ht']
    ring] at hh
  rw [mainTerm, ← Real.rpow_mul ht'.le]
  refine le_trans ?_ hh
  exact le_of_eq (by unfold y; ring)

theorem length_inverse_pair (hT : 1 ≤ T)
    (ht : 16 * (commonFactor δ k * pairError δ k) ≤ T ^ saving η σ₀) :
    shiftCost (T ^ yExp p e σ η δ) T e δ σ k * invEnergy (T ^ yExp p e σ η δ) T δ k *
      invError T p δ k ≤ 1 / 16 := by
  have ht' : 0 < T := by linarith
  let y := yExp p e σ η δ
  have hi : saving η σ₀ +
      (2 * (y * (1/2-σ)) + 2 * (e/2*δ+δ) + y * (3*δ) + δ + (p + δ)) ≤ 0 := by
    simpa only [y,add_assoc] using h.shifted_pair_exp r
  have hh := compare_powers hT ht hi
  rw [Real.rpow_zero, Real.rpow_add ht'] at hh
  rw [collect ht', invError]
  refine le_trans ?_ hh
  exact le_of_eq (by unfold y; ring)

theorem length_inverse_main (hT : 1 ≤ T)
    (ht : 16 * (commonFactor δ k * pairPole δ k * 2 * crowdFactor A δ M) ≤ T ^ saving η σ₀) :
    shiftCost (T ^ yExp p e σ η δ) T e δ σ k * invEnergy (T ^ yExp p e σ η δ) T δ k *
      invMain (T ^ yExp p e σ η δ) T A δ M k ≤ T ^ (finalExp p e σ + ε) / 16 := by
  have ht' : 0 < T := by linarith
  let y := yExp p e σ η δ
  have hi : saving η σ₀ +
      (2 * (y * (1/2-σ)) + 2 * (e/2*δ+δ) + y * (3*δ) + δ + y + 2*δ) ≤ finalExp p e σ + ε := by
    simpa only [y,add_assoc] using h.shifted_main_exp r
  have hh := compare_powers hT ht hi
  rw [Real.rpow_add ht', Real.rpow_add ht', ← power_sq ht' δ] at hh
  rw [collect ht', invMain]
  refine le_trans ?_ hh
  exact le_of_eq (by unfold y; ring)

end Margin

theorem uniform_density : Claim.cuspidalDensity := by
  intro A σ₀ ε hA hσ hε
  obtain ⟨η,δ,h⟩ := make_margin hA hσ hε
  let R := (A/2 + 3*δ)/δ + 2
  have hδ := h.pos
  have hr : 2 ≤ R := le_add_of_nonneg_left (by positivity)
  refine ⟨δ, R, h.pos, h.le, hr, ?_⟩
  intro M
  let k := M + 3
  have hv := tendsto_rpow_atTop h.save_pos
  have hx := tendsto_rpow_atTop h.positive
  filter_upwards [eventually_ge_atTop (1:ℝ), hx.eventually (eventually_ge_atTop (4 * (k:ℝ))),
    hv.eventually (eventually_ge_atTop (16 * pairError δ k)),
    hv.eventually (eventually_ge_atTop (16 * (pairPole δ k * crowdFactor A δ M))),
    hv.eventually (eventually_ge_atTop (16 * (commonFactor δ k * pairError δ k))),
    hv.eventually (eventually_ge_atTop
      (16 * (commonFactor δ k * pairPole δ k * 2 * crowdFactor A δ M)))]
    with T hT ht1 ht2 ht3 ht4 ht5
  intro ι B p e H hp hp' he he' _ hB hf σ hσ₀ hσ' S hS
  have r : Params A σ₀ p e σ := ⟨hp,hp',he,he',hσ₀,hσ'⟩
  obtain ⟨h1,h2,_⟩ := h.length_bounds r
  have hX := Real.one_le_rpow hT (h.positive.le.trans h1)
  have hXY := Real.rpow_le_rpow_of_exponent_le hT h2
  have hXk := ht1.trans (Real.rpow_le_rpow_of_exponent_le hT h1)
  have hc : e/2 + 3*δ ≤ δ * R := by
    rw [show R = (A/2 + 3*δ)/δ + 2 from rfl, mul_add, mul_div_cancel₀ _ hδ.ne']
    linarith
  have hL : T ^ yExp p e σ η δ = T ^ xExp p σ η * rootLength T e δ :=
    Real.rpow_add (by linarith) _ _
  exact density_criterion hB hT he he' h.pos h.quarter (le_refl k) hX hXY
    (by linarith [h.gap_le, Margin.width r]) hS hr hc hf hL hXk (by positivity) (h.length_pair r hT ht2)
    (h.length_main r hT ht3) (h.length_inverse_pair r hT ht4) (h.length_inverse_main r hT ht5)

end TruthMines.Results.CuspidalDensity
