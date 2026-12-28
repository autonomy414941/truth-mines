module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.LocalPressure
import Mathlib.Analysis.Convex.Integral

/-!
# A lower bound on the source pressure

By translation invariance the expected source is exactly the volume
times a single plaquette expectation. Jensen's inequality permits a
comparison on the scale of the logarithm of a partition function.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

namespace Cover

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

private theorem mean_source (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β : ℝ) (d : Direction) (x : Site4D L) :
    (∫ U, source β d U ∂(wilsonMeasure N L β)) =
      Fintype.card (Site4D L) * wilsonExpectation N L β (obs β d x) := by
  have he (a : Site4D L) (U : GaugeConfig N L) :
      obs β d x (translateConfig a U) = obs β d (x + a) U := by
    unfold obs torusPlaqDefect
    rw [plaquetteHolonomy_translateConfig]
    rfl
  have he' (y : Site4D L) :
      (∫ U, obs β d y U ∂(wilsonMeasure N L β)) = wilsonExpectation N L β (obs β d x) := by
    rw [integral_wilsonMeasure, ← wilsonExpectation_translateConfig β (y - x)
      (continuous_obs β d x)]
    simp_rw [he, show x + (y - x) = y by abel]
  unfold source
  rw [integral_finsetSum _
    (fun i _ => (continuous_obs β d i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp_rw [he']
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem source_lower (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β θ : ℝ) (d : Direction) (x : Site4D L) :
    Real.exp (Fintype.card (Site4D L) * (θ * wilsonExpectation N L β (obs β d x))) *
      modifiedZ N L β 0 d ≤ modifiedZ N L β θ d := by
  rw [modifiedZ_zero, modifiedZ_eq]
  apply mul_le_mul_of_nonneg_right _ (partitionFunction_pos _ _ _).le
  let f := fun U : GaugeConfig N L => θ * source β d U
  have hf : Continuous f := continuous_const.mul (continuous_source _ _)
  have he := convexOn_exp.map_integral_le (μ := wilsonMeasure N L β) Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  unfold f at he
  rw [integral_const_mul, mean_source N L β d x, mul_left_comm] at he
  exact he

theorem source_compare {V Z Z' Y Y' θ H X : ℝ} {n : ℕ} (hn : 0 < n)
    (hV : 0 < V) (hZ : 0 < Z) (hθ : 0 < θ)
    (h1 : Real.exp (V * (θ * X)) * Z ≤ Z')
    (h2 : Z' ^ n ≤ Real.exp ((n : ℝ) * V * θ) * Y')
    (h3 : Y' ≤ Real.exp ((n : ℝ) * V * (2 * θ * H)) * Y)
    (h4 : Y ≤ Real.exp ((n : ℝ) * V * θ) * Z ^ n) :
    X ≤ 2 * H + 2 := by
  have ht := (pow_le_pow_left₀ (by positivity) h1 n).trans
    (h2.trans (mul_le_mul_of_nonneg_left
      (h3.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)) (Real.exp_pos _).le))
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc (Real.exp (_ * _ * (2 * θ * H))),
    ← mul_assoc (Real.exp _), ← Real.exp_add, ← Real.exp_add] at ht
  have hc := Real.exp_le_exp.mp (le_of_mul_le_mul_right ht (pow_pos hZ _))
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) * V * θ by positivity)
  linarith only [hc]

end Cover

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
