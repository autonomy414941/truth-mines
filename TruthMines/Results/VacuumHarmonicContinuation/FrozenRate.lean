module

public import TruthMines.Results.VacuumHarmonicContinuation.Reciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Differentiation of the inverse trace with a fixed slice parameter -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s T' A C σ : ℝ}
  {x : Vec3} {f j : ℝ → ℝ} {v : Direction}

def frozen (g : Sym2Field4) (σ : ℝ) (j : ℝ → ℝ) (t : ℝ) :=
  recip g σ (fun _ => j t)

theorem fraction_rate {d e x y z : ℝ} (hp : d*x + z ≠ 0) :
    e * (d*x + z)⁻¹ + d * (-(d*x + z)⁻¹^2 * (e*x + d*(y+0) + 0)) =
      z * (d*x + z)⁻¹^2 * e - (d * (d*x + z)⁻¹)^2*y := by
  field_simp
  ring

namespace Schedule
variable (a : Schedule g R Λ T' σ j) (b : Patch g U R Λ)
  (hp : p ∈ strip R T')
include a b hp

theorem frozen_rate (i : Idx) :
    Rate g p i (frozen g σ j (p 0))
      (σ⁻¹*(reserve g σ j p)⁻¹^2*derivAlong g p i depth -
        (recip g σ j p)^2*traceD g p i) := by
  have hd : Rate g p i depth (derivAlong g p i depth) :=
    ⟨(depth_rate g hp.1.2.1 i).regular,rfl⟩
  have ht := (trace_rate b.geo (b.mem hp.1) i).add (Rate.const g p i (j (p 0)))
  have he := (hd.mul ht).add (Rate.const g p i σ⁻¹)
  refine (hd.mul (along_inv he (a.reserve_pos hp).ne')).congr ?_
  exact fraction_rate (a.reserve_pos hp).ne'

theorem frozen_reg : ContDiffAt ℝ 1 (frozen g σ j (p 0)) p :=
  (a.frozen_rate b hp 0).regular

theorem recip_error (hd : 0 < depth p) (i : J) :
    |derivAlong g p i.succ (frozen g σ j (p 0)) +
      recip g σ j p ^ 2 * traceFlow g p i.succ| ≤
      (2*Λ*(depth p)⁻¹ + 128*Λ*mag g 2 p)*recip g σ j p := by
  have hn := a.recip_nn hp
  have hr := a.reserve_pos hp
  have hs := a.pos
  have hl := b.pos
  have hy := mag_nn g 2 p
  rw [(a.frozen_rate b hp i.succ).rate,traceFlow,tangent_succ,
    show ∀ x y z w : ℝ, x - y*z + y*w = x - y*(z-w) by intros; ring]
  refine (bound_sub (bound_mul (held (by positivity)) (b.depth_space hp.1 i))
    (bound_mul (held (sq_nonneg _)) (b.trace_diff hp.1 i.succ))).trans ?_
  rw [add_mul]
  apply add_le_add
  · unfold recip
    have he := mul_le_mul_of_nonneg_right (a.reserve_lo hp)
      (show 0 ≤ Λ*(reserve g σ j p)⁻¹^2 by positivity)
    rw [show 2*Λ*(depth p)⁻¹*(depth p*(reserve g σ j p)⁻¹) =
      2*reserve g σ j p * (Λ*(reserve g σ j p)⁻¹^2) by field_simp]
    linarith only [he]
  have he := mul_le_mul_of_nonneg_right (a.small hp hd)
    (show 0 ≤ 32*Λ*mag g 2 p*recip g σ j p by positivity)
  linarith only [he]

end Schedule

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
