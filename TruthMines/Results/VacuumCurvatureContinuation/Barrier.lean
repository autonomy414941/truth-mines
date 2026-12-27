module

public import TruthMines.Results.VacuumCurvatureContinuation.Driven
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # A one-sided barrier at the terminal face and the wall -/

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
namespace Radial

variable {R b t : ℝ} {y : V} {F : ℝ → V}

def deeper (R b : ℝ) : Set V :=
  {q | -R < q 0 ∧ q 0 < b ∧ ‖space q‖ < -q 0}

theorem deeper_open (R b : ℝ) : IsOpen (deeper R b) := by
  have hc : Continuous (fun q : V => q 0) := (EuclideanSpace.proj 0).continuous
  exact (isOpen_lt continuous_const hc).inter ((isOpen_lt hc continuous_const).inter
    (isOpen_lt spatialMap.continuous.norm hc.neg))

theorem deeper_strip (R : ℝ) (hb : b < 0) : deeper R b ⊆ strip R b :=
  fun _ h => ⟨⟨h.1.le,h.2.1.trans hb,h.2.2.le⟩,h.2.1.le⟩

theorem deeper_interior (R : ℝ) (hb : b < 0) : deeper R b ⊆ interior (cone R) :=
  interior_maximal (fun _ hx => (deeper_strip R hb hx).1) (deeper_open R b)

theorem barrier {a : ℝ} (ha : t < a) (hr : -R < F t 0)
    (hh : ∀ u ∈ Icc t a, F u ∈ strip R b)
    (hd : HasDerivAt F y t) (hy : inward (F t) y) :
    F t ∈ deeper R b := by
  have hf := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have h0 : Tendsto (fun u => slope F t u 0) (𝓝[>] t) (𝓝 (y 0)) :=
    (EuclideanSpace.proj 0).continuous.continuousAt.tendsto.comp hf
  have hs : Tendsto (fun u => ‖space (slope F t u)‖) (𝓝[>] t) (𝓝 ‖space y‖) :=
    (spatialMap.continuous.continuousAt.tendsto.comp hf).norm
  have ht : ∀ᶠ u in 𝓝[>] t, t < u ∧ u < a :=
    Ioo_mem_nhdsGT ha
  refine ⟨hr,?_,lt_of_le_of_ne (hh t (left_mem_Icc.mpr ha.le)).1.2.2 ?_⟩
  · obtain ⟨u,⟨htu,hua⟩,hu⟩ := (ht.and (h0.eventually (lt_mem_nhds hy.1))).exists
    rw [slope_def_module] at hu
    change 0 < (u-t)⁻¹ * (F u 0 - F t 0) at hu
    exact (sub_pos.mp (pos_of_mul_pos_right hu (inv_pos.mpr
      (sub_pos.mpr htu)).le)).trans_le (hh u ⟨htu.le,hua.le⟩).2
  intro hw
  obtain ⟨u,⟨htu,hua⟩,hu⟩ := (ht.and (hs.eventually_lt h0 (hy.2 hw))).exists
  rw [slope_def_module,← spatialMap_apply,map_smul,map_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr htu)),
    spatialMap_apply,spatialMap_apply] at hu
  change _ < (u-t)⁻¹ * (F u 0 - F t 0) at hu
  have hm := lt_of_mul_lt_mul_left hu (inv_pos.mpr (sub_pos.mpr htu)).le
  rw [norm_sub_rev] at hm
  linarith [norm_sub_norm_le (space (F t)) (space (F u)),(hh u ⟨htu.le,hua.le⟩).1.2.2]

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
