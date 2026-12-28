module

public import TruthMines.Results.VacuumCumulativeContinuation.HigherOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Logarithmic control of the first moment and normal-frame amplification -/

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

def LogBudget (g : Sym2Field4) (R ε : ℝ) :=
  ∃ C : ℝ, ∀ t ∈ times R, spent g R t ≤ C + ε * Real.log (R/(-t))

def normalRate (Λ : ℝ) := max (200*Λ) (256*Λ^3)

def fullRate (Λ : ℝ) := max (driveRate Λ) (normalRate Λ)

def threshold (Λ : ℝ) := ((1:ℝ)/10000) / fullRate Λ

theorem normal_pos (hΛ : 2 ≤ Λ) : 0 < normalRate Λ :=
  lt_of_lt_of_le (by linarith : 0 < 200*Λ) (le_max_left _ _)

theorem full_pos (hΛ : 2 ≤ Λ) : 0 < fullRate Λ :=
  (normal_pos hΛ).trans_le (le_max_right _ _)

theorem threshold_pos (hΛ : 2 ≤ Λ) : 0 < threshold Λ :=
  div_pos (by norm_num) (full_pos hΛ)

theorem budget_growth (hΛ : 2 ≤ Λ) (hb : LogBudget g R (threshold Λ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ times R,
      growth g R (fullRate Λ) t ≤ C * (R/(-t))^((1:ℝ)/10000) := by
  obtain ⟨A,hA⟩ := hb
  have hk := full_pos hΛ
  refine ⟨max 1 (Real.exp (fullRate Λ*A)),le_max_left _ _,fun t ht => ?_⟩
  have hp := neg_pos.mpr ht.2
  have hr : 0 < R := hp.trans_le (neg_le.mpr ht.1)
  have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hA t ht) hk.le)
  unfold threshold at hx
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hk.ne',Real.exp_add,
    mul_comm ((1:ℝ)/10000),← Real.rpow_def_of_pos (div_pos hr hp)] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem budget_slow (hΛ : 2 ≤ Λ) (hb : LogBudget g R (threshold Λ)) :
    slow g R (fullRate Λ) := by
  obtain ⟨C,_,hc⟩ := budget_growth hΛ hb
  apply OrderBound.weaken (α := -(1/10000)) _ (by norm_num)
  refine order_bound (C := C * R ^ ((1:ℝ)/10000)) fun t ht => ?_
  have hp := neg_pos.mpr ht.2
  have hr := hp.trans_le (neg_le.mpr ht.1)
  exact (hc t ht).trans_eq (by
    rw [Real.div_rpow hr.le hp.le,Real.rpow_neg hp.le,div_eq_mul_inv,mul_assoc])

theorem normal_growth (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hb : LogBudget (dev.pullbackMetric Φ) R (threshold Λ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp (normalRate Λ * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C * (R / (-t₂)) ^ ((1 : ℝ) / 10000) := by
  obtain ⟨C,hC,hc⟩ := budget_growth hΛ hb
  refine ⟨C,hC,fun u v hu huv hv => ?_⟩
  have ht : v ∈ times R := ⟨hu.trans huv,hv⟩
  have hi : (∫ s in u..v, high (dev.pullbackMetric Φ) s) ≤ spent (dev.pullbackMetric Φ) R v := by
    refine intervalIntegral.integral_mono_interval hu huv le_rfl ?_
      ((high_cont W ht).intervalIntegrable_of_Icc ht.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using
      high_nn W (in_past ht (Ioc_subset_Icc_self hs))
  refine le_trans ?_ (hc _ ht)
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hi (normal_pos hΛ).le).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (spent_nn W ht)))

end TruthMines.Results.VacuumCumulativeContinuation
