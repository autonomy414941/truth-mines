module

public import TruthMines.Results.VacuumCumulativeContinuation.PowerScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The first-order energy power bound under a first moment budget -/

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

variable {K : ℝ}

theorem slow_late (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hs : slow (dev.pullbackMetric Φ) R K) :
    let g := dev.pullbackMetric Φ
    ∃ b ∈ times R, ∀ t ∈ Ico b 0, Late g R Λ K t := by
  intro g
  have hg : OrderBound R (-1/100) (growth g R K) := hs
  have ha : OrderBound R (-1/100) (baseline g R Λ K) :=
    hg.scale (zero_le_one.trans (amp_one hΛ _ _))
  have hw : OrderBound R (-1/100) (energy g 0) := ha.le fun t ht =>
    (le_mul_of_one_le_left (energy_nn _ _ _) (by linarith : 1 ≤ Λ)).trans
      (baseline_bound hR hΛ hk W ht)
  have he : OrderBound R ((-1/100)+(-1/100)) (low g) :=
    ((hw.sq fun _ _ => energy_nn _ _ _).scale (by norm_num : (0:ℝ) ≤ 1/16)).le
      fun t ht => (low_eq W ht).le
  have h₁ := ((order_power R 1).scale (reserve_nn Λ)).mul he (fun _ ht => low_nn W ht)
  obtain ⟨a,ha',haa⟩ := h₁.late hR (by norm_num) (by norm_num : (0:ℝ) < 1/2)
  have h₂ := ((hg.sq fun _ _ => (growth_pos _ _ _ _).le).scale
    (sq_nonneg (avgCoefficient K))).mul (order_power R (1/2))
      (fun _ ht => Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _)
  have h₃ := (ha.scale (zero_le_one.trans (tolerance_one Λ))).mul h₂
    (fun t ht => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _))
  obtain ⟨b,hb,hbb⟩ := h₃.late hR (by norm_num) zero_lt_one
  refine ⟨max (max a b) (-R/2),⟨ha'.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
    max_lt (max_lt ha'.2 hb.2) (by linarith)⟩,fun t ht => ?_⟩
  obtain ⟨hab,ht'⟩ := max_le_iff.mp ht.1
  obtain ⟨hat,hbt⟩ := max_le_iff.mp hab
  refine ⟨⟨ht.2,neg_pos.mpr ht.2,by linarith⟩,?_,hbb t ⟨hbt,ht.2⟩⟩
  simpa only [Real.rpow_one] using haa t ⟨hat,ht.2⟩

theorem energy_one_order (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hs : slow (dev.pullbackMetric Φ) R K) :
    OrderBound R (-101/100) (energy (dev.pullbackMetric Φ) 1) := by
  obtain ⟨b,hb,hl⟩ := slow_late hR hΛ hk W hs
  obtain ⟨μ,hμ,hm⟩ := first_energy hR hΛ hk W hb hl
  have hg := (OrderBound.scale hs hμ.le).mul (order_power R (-1))
    (fun _ ht => Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _)
  rw [show (-101:ℝ)/100 = -1/100 + (-1) by norm_num]
  apply hg.le
  intro t ht
  simpa only [allowance,Real.rpow_neg_one] using hm t ht

end TruthMines.Results.VacuumCumulativeContinuation
