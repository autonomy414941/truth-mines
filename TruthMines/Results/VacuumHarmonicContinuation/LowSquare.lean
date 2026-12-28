module

public import TruthMines.Results.VacuumHarmonicContinuation.OffsetBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unweighted third-jet bound throughout the cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {t R Λ : ℝ} {f : ℝ → ℝ}
  (b : Data g U R Λ f)
def squareCost (g : Sym2Field4) (r : ℕ) (t : ℝ) := cut t (fun p => mag g r p ^ 2)

theorem onBall.wave_density (a : Patch g U R Λ) (ht : t ∈ times R) {w : V → ℝ}
    (h : onBall t w) (r : ℕ) : onBall t (waveDensity g r w) :=
  (onBall.of_cont a.mass_cont (fun _ hx => point_outer ht hx)).mul
    (h.mul ((a.on_ball ht (mag_cont a.geo (r+1))).pow 2))

namespace Data
include b

theorem low_square : ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ times R, squareCost g 3 t ≤ C := by
  obtain ⟨B,_,hB⟩ := b.offset_bound
  let d := (Λ^2)⁻¹ * Real.exp (-(lowExponent Λ)*B)
  let w := lowWeight g R Λ f
  let e := waveEnergy g 2 w (-R)
  have hp : 0 < d := by
    have hl := b.pos
    unfold d
    positivity
  refine ⟨max 1 (e/d),le_max_left _ _,?_⟩
  intro t ht
  refine le_trans ?_ (le_max_right _ _)
  rw [le_div_iff₀ hp,mul_comm,squareCost,← cut_mul]
  have hw : onBall t w :=
    onBall.reg fun _ hx => b.tilt_cont (point_outer ht hx) b.loss.cont _
  refine le_trans ?_ (b.low_bound ht)
  apply cut_mono (((b.on_ball ht (mag_cont b.geo 3)).pow 2).cmul d)
    (onBall.wave_density b.toPatch ht hw 2)
  intro x hx
  exact (mul_le_mul_of_nonneg_right (b.slice_weight hB (point_outer ht hx))
    (sq_nonneg (mag g 3 (point t x)))).trans_eq (mul_assoc _ _ _)

end Data

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
