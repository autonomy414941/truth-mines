module

public import TruthMines.Results.VacuumCumulativeContinuation.LateSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The zeroth order flux pays for the characteristic part of the first derivative boundary -/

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

variable {K μ : ℝ}

theorem low_nn (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    0 ≤ low (dev.pullbackMetric Φ) t := by
  rw [low_eq W ht]
  positivity

theorem low_deriv (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    deriv (low g) t ≤ 6912*Λ^5 * high g t * low g t - escaping g t := by
  intro g
  rw [(low_law W ht).deriv,low_eq W ht]
  exact sub_le_sub ((low_production hΛ W ht).trans_eq (by unfold g; ring)) le_rfl

theorem ceiling_bounds (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hl : Late (dev.pullbackMetric Φ) R Λ K t) (μ : ℝ) :
    let g := dev.pullbackMetric Φ
    allowance g R K μ t ^ 2 * (1/2) ≤ ceiling g R Λ K μ t ∧
      ceiling g R Λ K μ t ≤ allowance g R K μ t ^ 2 := by
  intro g
  have hn : 0 ≤ reserve Λ * (-t) * low g t :=
    mul_nonneg (mul_nonneg (reserve_nn _) hl.reach.radius.le) (low_nn W hl.reach.present)
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hl.room] : (1:ℝ)/2 ≤
    1-reserve Λ * (-t) * low (dev.pullbackMetric Φ) t) (sq_nonneg _),
    mul_le_of_le_one_right (sq_nonneg _) (sub_le_self 1 hn)⟩

private theorem envelope_calc {z w : ℝ → ℝ} {a b c : ℝ}
    (hz : HasDerivAt z (z t * ((-t)⁻¹ + a)) t) (hw : HasDerivAt w b t) :
    HasDerivAt (fun u => z u ^ 2 * (1-c*(-u)*w u))
      ((2*((-t)⁻¹+a)*(1-c*(-t)*w t) + (c*w t - c*(-t)*b))*z t ^ 2) t := by
  have h := (hz.pow 2).mul ((((hasDerivAt_id' t).neg.const_mul c).mul hw).const_sub 1)
  convert h using 1
  simp only [Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat]
  ring

def margin (g : Sym2Field4) (R Λ K μ t : ℝ) :=
  ceiling g R Λ K μ t - unitCost Λ * improved g t

theorem margin_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (K μ : ℝ) :
    ContinuousOn (margin (dev.pullbackMetric Φ) R Λ K μ) (Icc (-R) t) := by
  let g := dev.pullbackMetric Φ
  have hw : ContinuousOn (low g) (Icc (-R) t) :=
    fun _ hs => (low_law W (in_past ht hs)).continuousAt.continuousWithinAt
  have hi : ContinuousOn (improved g) (Icc (-R) t) :=
    fun _ hs => (improved_law W (in_past ht hs)).continuousAt.continuousWithinAt
  exact (((allowance_cont W ht K μ).pow 2).mul
    (continuousOn_const.sub ((continuousOn_id.neg.const_mul (reserve Λ)).mul hw))).sub
    (hi.const_mul (unitCost Λ))

theorem margin_increase (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hμ : amplitude (dev.pullbackMetric Φ) R Λ ≤ μ)
    (hl : Late (dev.pullbackMetric Φ) R Λ K t)
    (hb : Below (dev.pullbackMetric Φ) R Λ K μ t) (hs : -R < t) :
    ∃ d, HasDerivAt (margin (dev.pullbackMetric Φ) R Λ K μ) d t ∧ 0 ≤ d := by
  let g := dev.pullbackMetric Φ
  have ht := hl.reach.present
  have hm := envelope_calc (c := reserve Λ)
    (allowance_deriv W ⟨hs,ht.2⟩ K μ) (low_law W ht).differentiableAt.hasDerivAt
  have hi := (improved_law W ht).differentiableAt.hasDerivAt.const_mul (unitCost Λ)
  refine ⟨_,hm.sub hi,sub_nonneg.mpr ?_⟩
  have hc := charge_bound hΛ hk (escaping_nn W ht) hl.reach.radius
    (high_nn W ht) (low_nn W ht) hl.room (low_deriv hΛ W ht)
  have h₁ := cost_all hΛ W ht (late_bound hR hΛ hk W hμ hl hb).1
  refine (mul_le_mul_of_nonneg_left h₁ (unitCost_nn _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

end TruthMines.Results.VacuumCumulativeContinuation
