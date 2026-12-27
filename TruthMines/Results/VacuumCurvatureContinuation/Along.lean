module

public import TruthMines.Results.VacuumCurvatureContinuation.Kato
public import TruthMines.Results.VacuumCumulativeContinuation.RayDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Segment inequalities including the zero set of the norm -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ}

theorem connection_cont (h : Data g E R Λ) : ContinuousOn (connection g E) (cone R) := by
  have hc : ContinuousOn (gauge g E) (cone R) := fun _ hp =>
    (h.gauge_smooth hp).continuousAt.continuousWithinAt
  exact (continuous_norm (E := V →L[ℝ] End)).comp_continuousOn hc

theorem along (h : Data g E R Λ) (j : ℕ) {q : ℝ → V} {v : V} {r K : ℝ}
    {G H : ℝ → ℝ} (hr : 0 ≤ r) (hk : 0 ≤ K)
    (hc : ContinuousOn q (Icc 0 r)) (hd : ∀ s ∈ Ioo 0 r, HasDerivAt q v s)
    (hm : MapsTo q (Icc 0 r) (cone R))
    (hg : ContinuousOn G (Icc 0 r)) (hh : ContinuousOn H (Icc 0 r))
    (hn : ∀ s ∈ Icc 0 r, 0 ≤ G s ∧ 0 ≤ H s)
    (hb : ∀ s ∈ Icc 0 r, kato Λ j * ‖v‖ *
      (amplitude g E (j+1) (q s) + connection g E (q s) * amplitude g E j (q s)) ≤
      K * (G s + H s * amplitude g E j (q s))) :
    RayStep r K H (fun s => amplitude g E j (q s)) G := by
  refine ⟨hr,hk,(h.amp_cont j).comp hc hm,hg,hh,fun s hs => ⟨amp_nn _ _ _ _,hn s hs⟩,?_⟩
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  have hp := hm hs'
  have hd' := (h.square_deriv hp j).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  refine ⟨_,hd'.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    exact h.squared (hm hu) j
  have he := neg_le_abs (fderiv ℝ (square g E j) (q s) v)
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (amp_nn g E j (q s))
  linarith only [he.trans (kato_estimate h hp j v),mul_le_mul_of_nonneg_left (hb s hs') hn]

theorem segment {t : ℝ} {x y : Space} (s : ℝ) :
    HasDerivAt (fun u => location t (mix u x y)) (base y (location t x) - location t x) s := by
  simp_rw [← path_at,path_apply]
  simpa only [one_smul] using
    (((hasDerivAt_id' s).smul_const (base y (location t x)-location t x)).const_add (location t x))

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
