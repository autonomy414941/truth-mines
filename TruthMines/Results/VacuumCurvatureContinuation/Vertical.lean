module

public import TruthMines.Results.VacuumCurvatureContinuation.FourthDual
public import TruthMines.Results.VacuumCurvatureContinuation.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Duality for time integrals of fourth moments -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Average

open TruthMines.VacuumShrinkingEndContinuation

variable {a b : ℝ} {G : ℝ → Space → ℝ} {f k : Space → ℝ} {q : ℝ → ℝ}

theorem vertical_swap (hab : a ≤ b)
    (hG : ContinuousOn G.uncurry (Icc a b ×ˢ ball)) :
    (∫ x in ball, ∫ s in a..b, G s x) = ∫ s in a..b, ∫ x in ball, G s x := by
  simp_rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  symm
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hG.integrableOn_compact (isCompact_Icc.prod ball_compact)

theorem vertical_dual (hab : a ≤ b) (hG : ContinuousOn G.uncurry (Icc a b ×ˢ ball))
    (hf : ContinuousOn f ball) (hq : ContinuousOn q (Icc a b))
    (he : ∀ s ∈ Icc a b, four (G s) ≤ q s) :
    (∫ x in ball, f x^3 * ∫ s in a..b, G s x) ≤ four f^3 * ∫ s in a..b, q s := by
  let H := fun s x => f x^3 * G s x
  have hu : ContinuousOn H.uncurry (Icc a b ×ˢ ball) :=
    ((hf.comp continuousOn_snd (fun _ h => h.2)).pow 3).mul hG
  have hc : ContinuousOn (fun s => ∫ x in ball, H s x) (Icc a b) :=
    continuousOn_setIntegral_closedBall isCompact_Icc 0 1 hu
  have hswap := vertical_swap hab hu
  simp only [H,intervalIntegral.integral_const_mul] at hswap
  refine hswap.trans_le ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    (hc.intervalIntegrable_of_Icc hab) ((hq.const_mul _).intervalIntegrable_of_Icc hab) ?_
  intro s hs
  have hj : ContinuousOn (G s) ball :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,hx⟩)
  exact (dual hf hj).trans (mul_le_mul_of_nonneg_left (he _ hs) (pow_nonneg (four_nn _) 3))

theorem vertical (hab : a ≤ b) (hG : ContinuousOn G.uncurry (Icc a b ×ˢ ball))
    (hf : ContinuousOn f ball) (hn : ∀ x ∈ ball, 0 ≤ f x)
    (hk : ContinuousOn k ball) (hq : ContinuousOn q (Icc a b))
    (he : ∀ s ∈ Icc a b, four (G s) ≤ q s)
    (hb : ∀ x ∈ ball, f x ≤ k x + ∫ s in a..b, G s x) :
    four f ≤ four k + ∫ s in a..b, q s := by
  have hq₀ := intervalIntegral.integral_nonneg (μ := volume) hab fun s hs => (four_nn _).trans (he s hs)
  apply four_test _ (add_nonneg (four_nn _) hq₀)
  have hu : ContinuousOn (fun x => ∫ s in a..b, G s x) ball :=
    continuousOn_intervalIntegral_compact (F := fun p => G p.2 p.1) ball_compact hab
      (hG.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩))
  have h₁ : IntegrableOn (fun x => f x ^ 3 * k x) ball volume :=
    ((hf.pow 3).mul hk).integrableOn_compact ball_compact
  have h₂ : IntegrableOn (fun x => f x ^ 3 * ∫ s in a..b, G s x) ball volume :=
    ((hf.pow 3).mul hu).integrableOn_compact ball_compact
  have hd := add_le_add (dual hf hk) (vertical_dual hab hG hf hq he)
  rw [mul_add]
  refine le_trans ?_ hd
  rw [← integral_add h₁ h₂]
  refine setIntegral_mono_on (((hf.pow 3).mul hf).integrableOn_compact ball_compact)
    (h₁.add h₂) ball_compact.measurableSet fun x hx => ?_
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (hb x hx) (pow_nonneg (hn x hx) 3)

end Average

end TruthMines.Results.VacuumCurvatureContinuation
