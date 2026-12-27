module

public import TruthMines.Results.VacuumCurvatureContinuation.Hardy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport cost is small on sufficiently late slices -/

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

namespace Time

variable {R r t u c : ℝ} {f : ℝ → ℝ}

theorem weighted_le (ht : t < 0) (hu : u ≤ t) :
    weight (1/4) t * weight (-1/4) u ≤ 1 := by
  have he : weight (1/4) t ≤ weight (1/4) u :=
    Real.rpow_le_rpow (neg_pos.mpr ht).le (neg_le_neg hu) (by norm_num)
  have hh := weight_pos (hu.trans_lt ht) (-1/4)
  refine (mul_le_mul_of_nonneg_right he hh.le).trans_eq ?_
  rw [weight_mul (hu.trans_lt ht)]
  norm_num [weight]

theorem Budget.split_envelope (h : Budget R f) (c : ℝ)
    (hu : u ∈ span R) (ht : t ∈ span R) (hut : u ≤ t) :
    (-t) * envelope R c f t ≤ weight (1/4) t * bank R c f u + ∫ s in u..t, f s := by
  rw [env_scale ht.2,bank,bank,split h.load_cont hu hut ht,← add_assoc,mul_add,
    ← intervalIntegral.integral_const_mul]
  have he : Icc u t ⊆ span R := (Icc_subset_Icc_left hu.1).trans (earlier ht)
  refine add_le_add le_rfl (intervalIntegral.integral_mono_on hut
    (((h.load_cont.mono he).const_mul _).intervalIntegrable_of_Icc hut)
    ((h.smooth.mono he).intervalIntegrable_of_Icc hut) ?_)
  intro s hs
  rw [load,← mul_assoc]
  exact mul_le_of_le_one_left (h.sign _ (he hs)) (weighted_le ht.2 hs.2)

theorem Budget.tail (h : Budget R f) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ t ∈ span r, (-t) * envelope R c f t ≤ ε := by
  have hd := half_pos he
  obtain ⟨u,hu,hsmall⟩ := h.small hd
  have ht : Tendsto (fun t : ℝ => weight (1/4) t * bank R c f u) (𝓝 0) (𝓝 0) := by
    have hp : ContinuousAt (fun t : ℝ => weight (1/4) t * bank R c f u) 0 :=
      (continuousAt_id.neg.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 1/4))).mul
        continuousAt_const
    simpa [weight,Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)] using hp.tendsto
  have hn : ∀ᶠ t in 𝓝[<] (0:ℝ), weight (1/4) t * bank R c f u < ε/2 :=
    (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hd)
  obtain ⟨v,hv,hv'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  obtain ⟨z,hz,hz'⟩ := exists_between (max_lt hu.2 (show v < 0 from hv))
  have hzr := hu.1.trans (le_trans (le_max_left _ _) hz.le)
  refine ⟨-z, neg_pos.mpr hz',by linarith,?_⟩
  intro t ht
  have hzt : z ≤ t := by simpa only [neg_neg] using ht.1
  have hut := le_trans (le_max_left u v) (hz.le.trans hzt)
  have htv := (le_max_right u v).trans_lt (hz.trans_le hzt)
  have ht' : t ∈ span R := ⟨hzr.trans hzt,ht.2⟩
  have hl : weight (1/4) t * bank R c f u < ε/2 := hv' ⟨htv,ht.2⟩
  exact (h.split_envelope c hu ht' hut).trans (by linarith [hsmall t ht' hut])

end Time

end TruthMines.Results.VacuumCurvatureContinuation
