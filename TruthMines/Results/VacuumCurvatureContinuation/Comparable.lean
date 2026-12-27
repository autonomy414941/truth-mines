module

public import TruthMines.Results.VacuumCurvatureContinuation.Deformation
public import TruthMines.Results.VacuumCumulativeContinuation.Density
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform comparisons for energy densities -/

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
namespace Energy

structure Comparable (c x y : ℝ) : Prop where
  pos : 0 < c
  left : 0 ≤ x
  right : 0 ≤ y
  forward : x ≤ c*y
  back : y ≤ c*x

variable {c d x y z : ℝ}

theorem Comparable.flip (h : Comparable c x y) : Comparable c y x :=
  ⟨h.pos,h.right,h.left,h.back,h.forward⟩

theorem Comparable.trans (h : Comparable c x y) (h' : Comparable d y z) :
    Comparable (c*d) x z :=
  ⟨mul_pos h.pos h'.pos,h.left,h'.right,
    (h.forward.trans (mul_le_mul_of_nonneg_left h'.forward h.pos.le)).trans_eq
      (by ring),
    (h'.back.trans (mul_le_mul_of_nonneg_left h.back h'.pos.le)).trans_eq
      (by ring)⟩

theorem comparable_mul (hc : 0 < c) (hd : d ∈ Icc c⁻¹ c) (hx : 0 ≤ x) :
    Comparable c (d*x) x := by
  have hp := (inv_pos.mpr hc).le.trans hd.1
  exact ⟨hc,mul_nonneg hp hx,hx,mul_le_mul_of_nonneg_right hd.2 hx,
    (show x = c * (c⁻¹ * x) by rw [mul_inv_cancel_left₀ hc.ne']).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd.1 hx) hc.le)⟩

def flux (g : Tensor) (p : V) (J T : Col) := -Frame.inner g p J T

theorem change_flux {g : Tensor} {p : V} {U : Set V} {J T N : Col}
    (hl : IsLorentzianMetric4 g U) (hp : p ∈ U)
    (ht : Frame.inner g p T T = -1) (hn : Frame.inner g p N N = -1)
    (hb : flux g p T N ∈ Ioc 0 c) (hj : IsFutureCausalRel4 g p T J) :
    IsFutureCausalRel4 g p N J ∧ Comparable (2*c) (flux g p J N) (flux g p J T) := by
  have hc := hb.1.trans_le hb.2
  obtain ⟨h,hlo,hhi⟩ := (two_observer_causal_flux_and_metric_bounds4 hl hp ht hn hb.1).2.1 J hj
  have he := mul_le_mul_of_nonneg_left hb.2 (by norm_num : (0:ℝ) ≤ 2)
  have hf : 0 ≤ flux g p J N := neg_nonneg.mpr h.2
  have hh : 0 ≤ flux g p J T := neg_nonneg.mpr hj.2
  refine ⟨h,by positivity, hf,hh, hhi.trans (mul_le_mul_of_nonneg_right he hh),?_⟩
  exact ((inv_mul_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hb.1)).mp hlo).trans
    (mul_le_mul_of_nonneg_right he hf)

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
