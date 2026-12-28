module

public import TruthMines.Results.VacuumCumulativeContinuation.BarrierConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The comparison scale and its monotone history -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

variable {K μ u : ℝ}

def amplitude (g : Sym2Field4) (R Λ : ℝ) := 1 + Λ * energy g 0 (-R)

def allowance (g : Sym2Field4) (R K μ t : ℝ) := μ * growth g R K t * (-t)⁻¹

def ceiling (g : Sym2Field4) (R Λ K μ t : ℝ) :=
  allowance g R K μ t ^ 2 * (1-reserve Λ * (-t) * low g t)

theorem amp_one (hΛ : 2 ≤ Λ) (g : Sym2Field4) (R : ℝ) : 1 ≤ amplitude g R Λ :=
  le_add_of_nonneg_right (mul_nonneg (by linarith) (energy_nn _ _ _))

theorem growth_mono (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    (hk : 0 ≤ K) : MonotoneOn (growth (dev.pullbackMetric Φ) R K) (Icc (-R) t) := by
  intro u hu v hv huv
  unfold growth spent
  rw [Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hu.1 huv
    ?_ ((high_cont W (in_past ht hv)).intervalIntegrable_of_Icc hv.1)) hk
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using
    high_nn W (in_past (in_past ht hv) (Ioc_subset_Icc_self hs))

theorem growth_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) (K : ℝ) :
    ContinuousOn (growth (dev.pullbackMetric Φ) R K) (Icc (-R) t) :=
  Real.continuous_exp.comp_continuousOn
    ((primitive_cont ht.1 (high_cont W ht)).const_mul K)

theorem growth_deriv (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ Ioo (-R) 0) (K : ℝ) :
    let g := dev.pullbackMetric Φ
    HasDerivAt (growth g R K) (growth g R K t * (K*high g t)) t := by
  obtain ⟨s,hs,hs'⟩ := exists_between ht.2
  have hs'' : s ∈ times R := ⟨(ht.1.trans hs).le,hs'⟩
  exact ((primitive_deriv (high_cont W hs'') (s := t) ⟨ht.1,hs⟩).const_mul K).exp

theorem allowance_mono (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    (hk : 0 ≤ K) (hμ : 0 ≤ μ) :
    MonotoneOn (allowance (dev.pullbackMetric Φ) R K μ) (Icc (-R) t) := by
  intro s hs u hu hsu
  exact mul_le_mul (mul_le_mul_of_nonneg_left (growth_mono W ht hk hs hu hsu) hμ)
    (by simpa only [one_div] using
      one_div_le_one_div_of_le (neg_pos.mpr (in_past ht hu).2) (neg_le_neg hsu))
    (inv_nonneg.mpr (neg_nonneg.mpr (in_past ht hs).2.le))
    (mul_nonneg hμ (growth_pos _ _ _ _).le)

theorem allowance_pos (ht : t < 0) (hμ : 0 < μ) (g : Sym2Field4) (R K : ℝ) :
    0 < allowance g R K μ t :=
  mul_pos (mul_pos hμ (growth_pos _ _ _ _)) (inv_pos.mpr (neg_pos.mpr ht))

theorem allowance_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) (K μ : ℝ) :
    ContinuousOn (allowance (dev.pullbackMetric Φ) R K μ) (Icc (-R) t) :=
  ((growth_cont W ht K).const_mul μ).mul
    (continuousOn_id.neg.inv₀ fun _ hs => (neg_pos.mpr (in_past ht hs).2).ne')

theorem allowance_deriv (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ Ioo (-R) 0) (K μ : ℝ) :
    let g := dev.pullbackMetric Φ
    HasDerivAt (allowance g R K μ)
      (allowance g R K μ t * ((-t)⁻¹ + K*high g t)) t := by
  intro g
  have h := ((growth_deriv W ht K).const_mul μ).mul
    ((hasDerivAt_id' t).neg.inv (neg_pos.mpr ht.2).ne')
  convert h using 1
  · rfl
  simp only [Pi.inv_apply,Pi.neg_apply,allowance,g]
  have hn := ht.2.ne
  field_simp
  ring

end TruthMines.Results.VacuumCumulativeContinuation
