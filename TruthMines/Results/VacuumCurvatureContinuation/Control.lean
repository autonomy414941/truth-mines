module

public import TruthMines.Results.VacuumCurvatureContinuation.InitialJacobi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform constants for transported components -/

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

structure Control (g : Tensor) (E : Tetrad) (R Λ M : ℝ) where
  data : Data g E R Λ
  one : 1 ≤ M
  lift : ∀ p ∈ cone R, ‖push E p‖ ≤ M
  dual : ∀ p ∈ cone R, ‖co g E p‖ ≤ M
  connection : ∀ p ∈ cone R, ‖gauge g E p‖ ≤ M
  force : ∀ p ∈ cone R, ∀ x y, ‖field (gauge g E) p x y‖ ≤ M * ‖x‖ * ‖y‖
  curv : ∀ p ∈ cone R, size g E p ≤ M
  grad : ∀ p ∈ cone R, amplitude g E 1 p ≤ M

variable {g : Tensor} {E : Tetrad} {R Λ M : ℝ}

theorem control (h : Energy.Context g E R Λ) (hf : finiteCurvature g E R) :
    ∃ M, Nonempty (Control g E R Λ M) := by
  obtain ⟨K,hK,hk⟩ := Estimates.connection_estimate h hf
  obtain ⟨C,hC,hc⟩ := Estimates.curvature_estimates h hf 0
  rw [start] at hc
  obtain ⟨D,hD,hd⟩ := Estimates.curvature_estimates h hf 1
  let M := 1 + 8*cap Λ + K + multiplier Λ*C + C + D
  have hp := cap_pos h.toData.positive
  have hm := multiplier_nn Λ
  have hq := mul_nonneg hm hC.le
  refine ⟨M,⟨⟨h.toData,by unfold M; linarith,
    fun _ hx => (push_le h.toData hx).trans (by unfold M; linarith),
    fun _ hx => (co_le h.toData hx).trans (by unfold M; linarith),
    fun _ hx => (hk _ hx).trans (by unfold M; linarith),?_,
    fun _ hx => (hc _ hx).trans (by unfold M; linarith),
    fun _ hx => (hd _ hx).trans (by unfold M; linarith)⟩⟩⟩
  intro p hx x y
  refine (h.toData.field_estimate hx x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left (hc p hx) hm).trans (by unfold M; linarith)

theorem Control.positive (h : Control g E R Λ M) : 0 < M := zero_lt_one.trans_le h.one

def bend (M : ℝ) := 8 * M^3

theorem Control.bend_pos (h : Control g E R Λ M) : 0 < bend M := by
  have hm := h.positive
  unfold bend
  positivity

theorem Control.mono (h : Control g E R Λ M) : M^2 ≤ M^3 := by
  rw [pow_succ M 2]
  exact le_mul_of_one_le_right (sq_nonneg _) h.one

def costX (M : ℝ) := 8*M*bend M

/-- Uniform smallness requirements on the initial radial velocity. -/
def short (M : ℝ) (u : V) := ‖shot u‖ ≤ 1 ∧ 4*(bend M * ‖shot u‖) ≤ 1

structure Holds (f : Family g E) (R : ℝ) (u : V) : Prop where
  ok : f.good u
  inCone : ∀ s ∈ Icc (0:ℝ) 1, f.pos (s,u) ∈ cone R
  near : ∀ s ∈ Icc (0:ℝ) 1, ‖f.mat (s,u) - 1‖ ≤ 1

theorem Holds.origin {f : Family g E} {u : V} (h : Holds f R u) :
    orig u ∈ cone R := by
  rw [← f.pos_zero]
  exact h.inCone _ (left_mem_Icc.mpr zero_le_one)

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
