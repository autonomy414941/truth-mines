module

public import TruthMines.Results.VacuumCurvatureContinuation.Wedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Fermi-type patch centered on the original time axis -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

def extent (g : Tensor) (E : Tetrad) (r : ℝ) := -clock g E (-r)
def diag (d : ℝ) := orig + d • includeSpace.comp spatialMap
def timeProj : V →L[ℝ] ℝ := EuclideanSpace.proj 0

@[simp] theorem timeProj_apply (q : V) : timeProj q = q 0 := rfl

theorem diag_eq (d : ℝ) (q : V) : diag d q = event (q 0) (d • space q) := by
  rw [event_sum,map_smul]
  rfl

theorem diag_norm {r d : ℝ} (hr : 0 < r) (hr' : r < 1) (hd : dilation r d) (x : V) :
    ‖x‖ ≤ ‖diag d x‖ ∧ ‖diag d x‖ ≤ 2*‖x‖ := by
  rw [diag_eq]
  have h2 := norm_event (x 0) (d • space x)
  rw [norm_smul,Real.norm_eq_abs,show |d| = 1+r/4 from hd] at h2
  have he : ‖space x‖ ≤ (1+r/4)*‖space x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  have hl : (1+r/4)*‖space x‖ ≤ 2*‖space x‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨le_of_sq_le_sq ?_ (norm_nonneg _),le_of_sq_le_sq ?_ (by positivity)⟩
  · rw [h2,norm_eq x]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) he 2)
  rw [h2,mul_pow (2:ℝ),norm_eq x]
  linarith [pow_le_pow_left₀ ((norm_nonneg _).trans he) hl 2,sq_nonneg (x 0)]

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r d : ℝ} {q : V} (c : Setup g E R Λ M r)

def seed (d : ℝ) (q : V) :=
  event (c.back (q 0)) (space (remaining g E 0 (c.back (q 0))) + d • space q)

def patch (d : ℝ) := radial g E ∘ c.seed d

def grounds (q : V) := c.back (q 0)

theorem stamp (hq : q ∈ wedge (extent g E r) r) :
    q 0 ∈ Ioo (clock g E (-r)) 0 := by
  have he := hq.1
  rw [extent,neg_neg] at he
  exact ⟨he,hq.2.1⟩

theorem seeds (hd : dilation r d) (hq : q ∈ wedge (extent g E r) r) :
    ‖shot (c.seed d q)‖ ≤ 6*M*(-c.grounds q) ∧ short M (c.seed d q) ∧
      ∃ f : Family g E, Safe f R (c.seed d q) := by
  have ht := c.back_local (stamp hq)
  apply inside c.size c.ctrl c.facing ⟨ht.1.le,ht.2⟩
  rw [add_sub_cancel_left,c.recover (stamp hq)]
  exact dilated c.size.pos c.size.one hd hq

theorem seed_origin (d : ℝ) (q : V) :
    orig (c.seed d q) = center (c.grounds q) := by
  rw [orig_event,seed,event_time,center_eq,grounds]

theorem patch_at (hd : dilation r d) (hq : q ∈ wedge (extent g E r) r) :
    c.patch d q ∈ interior (cone R) := by
  obtain ⟨f,h⟩ := (c.seeds hd hq).2.2
  rw [patch,Function.comp_apply,Family.radial_eq h.ok]
  exact h.interior_pos 1 (right_mem_Icc.mpr zero_le_one)

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
