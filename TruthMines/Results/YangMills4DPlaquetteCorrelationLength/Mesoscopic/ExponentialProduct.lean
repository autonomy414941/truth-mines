module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.LocalPressure
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.ExponentialMoment

/-!
# Exponential tests and the even-torus source bound

The chessboard estimate controls products over every subset, including
the empty one. Expanding a finite product bounds the logarithmic moment
of the sum, without any claim of independence for the Wilson law.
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

private theorem exp_small {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have ht : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-x)]
  have hl : Real.exp x * (1 - x) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans_eq
      (mul_inv_cancel₀ (Real.exp_pos _).ne')
  apply le_of_mul_le_mul_right _ (show 0 < 1 - x by linarith)
  nlinarith only [hl, hx, hs]

private theorem product_int {I Ω : Type} [Fintype I] [MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : I → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) {H a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ S : Finset I, (∫ ω, ∏ x ∈ S, f x ω ∂μ) ≤ H ^ S.card) :
    (∫ ω, ∏ x : I, (1 + a * f x ω) ∂μ) ≤ (1 + a * H) ^ Fintype.card I := by
  classical
  have hi (S : Finset I) : Integrable (fun ω => ∏ x ∈ S, a * f x ω) μ :=
    (continuous_finsetProd _ fun i _ => continuous_const.mul (hf i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (1 + a * H) ^ Fintype.card I = ∏ _i : I, (1 + a * H) := by simp
  rw [he]
  simp_rw [Finset.prod_one_add]
  rw [integral_finsetSum _ (fun s _ => hi s)]
  refine Finset.sum_le_sum fun S _ => ?_
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hp S) (pow_nonneg ha _)

theorem source_even_bound (hN : 1 ≤ N) {β θ H : ℝ} (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    (hs : θ * Real.exp (2 * β) ≤ 1 / 2) (d : Direction)
    (hp : ∀ S : Finset (Site4D L),
      wilsonExpectation N L β (fun U => ∏ x ∈ S, obs β d x U) ≤ H ^ S.card) :
    modifiedZ N L β θ d ≤
      Real.exp (Fintype.card (Site4D L) * (2 * θ * H)) * modifiedZ N L β 0 d := by
  rw [modifiedZ_zero, modifiedZ_eq]
  apply mul_le_mul_of_nonneg_right _ (partitionFunction_pos _ _ _).le
  have hc : Continuous (fun U : GaugeConfig N L => Real.exp (θ * source β d U)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_source _ _))
  have hg : Continuous (fun U : GaugeConfig N L => ∏ i : Site4D L, (1 + 2 * θ * obs β d i U)) :=
    continuous_finsetProd _ fun _ _ => continuous_const.add
      (continuous_const.mul (continuous_obs _ _ _))
  have hb (U : GaugeConfig N L) :
      Real.exp (θ * source β d U) ≤ ∏ i : Site4D L, (1 + 2 * θ * obs β d i U) := by
    rw [source, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    rw [mul_assoc]
    exact exp_small (mul_nonneg hθ (Real.exp_pos _).le)
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (obs_bound hN hβ _ U)) hθ).trans hs)
  refine (integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hb).trans ?_
  refine (product_int (fun x => continuous_obs β d x) (show 0 ≤ 2 * θ by positivity)
    (fun S => by rw [integral_wilsonMeasure]; exact hp S)).trans ?_
  rw [Real.exp_nat_mul]
  have h0 : 0 ≤ H := by
    have ht := hp {0}
    rw [Finset.card_singleton, pow_one, ← integral_wilsonMeasure] at ht
    exact (integral_nonneg fun U => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le).trans ht
  exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (2 * θ * H)]) _

end Cover

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
