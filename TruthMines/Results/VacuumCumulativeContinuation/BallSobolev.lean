module

public import TruthMines.Results.VacuumCumulativeContinuation.ExtensionCost
public import TruthMines.Results.VacuumCumulativeContinuation.Euclidean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sobolev on closed balls with no boundary condition -/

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
variable {t : ℝ} {U : Set Vec3} {f G : Vec3 → ℝ}

theorem ball_sobolev (ht : t < 0) (hu : IsOpen U) (hb : ballAt t ⊆ U)
    (hf : ContinuousOn f (ballAt t)) (hn : ∀ x ∈ ballAt t, 0 ≤ f x)
    {F : Vec3 → ℝ} (hd : ContDiffOn ℝ 1 F U) (he : ∀ x ∈ ballAt t, F x = f x ^ 4)
    (hn' : ∀ x, 0 ≤ F x) :
    (body t).total (fun x => (f x ^ 3) ^ 2) ≤
      euclideanConstant * ((body t).total (layerCost (-t) F)) ^ (3/2:ℝ) := by
  let r := -t
  have hr : 0 < r := neg_pos.mpr ht
  obtain ⟨d,hd',hu'⟩ := (isCompact_closedBall (0:Vec3) r).exists_cthickening_subset_open hu hb
  rw [cthickening_closedBall hd'.le hr.le] at hu'
  obtain ⟨s,hs,hsr,hs'⟩ := exists_seq_strictAnti_tendsto r
  let B (n : ℕ) := Metric.closedBall (0 : Vec3) (s n)
  have hm : Antitone B := fun _ _ h => Metric.closedBall_subset_closedBall (hs.antitone h)
  have hsU : ∀ᶠ n in atTop, B n ⊆ U ∧ s n ≤ 2*r := by
    filter_upwards [hs'.eventually (gt_mem_nhds (show r < d+r by linarith)),
      hs'.eventually (gt_mem_nhds (show r < 2*r by linarith))] with n h₁ h₂
    exact ⟨(Metric.closedBall_subset_closedBall (le_of_lt h₁)).trans hu',le_of_lt h₂⟩
  have hi : (⋂ n, B n) = ballAt t := by
    ext x
    rw [mem_iInter]
    change (∀ n, x ∈ Metric.closedBall (0 : Vec3) (s n)) ↔ x ∈ Metric.closedBall 0 r
    simp only [Metric.mem_closedBall]
    exact ⟨fun h => ge_of_tendsto' hs' h,fun h i => h.trans (hsr i).le⟩
  obtain ⟨n,hU,_⟩ := hsU.exists
  have hlim := tendsto_setIntegral_of_antitone (f := layerCost r F) (μ := volume)
    (fun _ => measurableSet_closedBall) hm
    ⟨n, ((layer_cont r hu hd).mono hU).integrableOn_compact (isCompact_closedBall _ _)⟩
  rw [hi] at hlim
  rw [body_eq t (layerCost (-t) F)]
  apply ge_of_tendsto ((hlim.rpow_const (p := 3/2) (Or.inr (by norm_num))).const_mul
    euclideanConstant)
  filter_upwards [hsU] with i h
  have hi : HasCompactSupport (taper r (s i) * F) := by
    refine HasCompactSupport.of_support_subset_isCompact (K := ballAt (-(s i)))
      (isCompact_closedBall _ _)
      (Function.support_subset_iff'.mpr ?_)
    exact fun x hx => cut_off hr (hsr i) F hx
  have hh := euclidean_sobolev (cut_reg hr (hsr i) hu h.1 hd) hi hf hn (fun x hx => by
    rw [Pi.mul_apply,taper_one hr (hsr i) (by simpa [ballAt,r] using hx),one_mul,he x hx])
  refine hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg fun _ => norm_nonneg _) ?_ (by norm_num))
    euclidean_nonneg)
  have hcost := extension_cost hr (hsr i) h.2 hu h.1 hd hn'
  rw [body_eq] at hcost
  simpa only [ballAt,neg_neg,B] using hcost

end TruthMines.Results.VacuumCumulativeContinuation
