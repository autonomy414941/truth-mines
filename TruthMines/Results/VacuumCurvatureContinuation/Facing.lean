module

public import TruthMines.Results.VacuumCurvatureContinuation.Minkowski
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Coordinate and frame time orientations -/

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

def localize (g : Tensor) (E : Tetrad) (p : V) := vec.comp (co g E p)
def realize (E : Tetrad) (p : V) := (push E p).comp flat
def north (g : Tensor) (E : Tetrad) (p : V) := vec (project g E p (normal (g p)))

structure Facing (g : Tensor) (E : Tetrad) (R Λ : ℝ) : Prop where
  clear : clearance g R Λ
  unit : ∀ p ∈ cone R, mink (north g E p) (north g E p) = -1
  time : ∀ p ∈ cone R, north g E p 0 ∈ Icc 1 Λ
  bounds : ∀ p ∈ cone R, lapse (g p) ∈ Icc Λ⁻¹ Λ
  reading : ∀ p ∈ cone R, ∀ v : V,
    -mink (localize g E p v) (north g E p) = lapse (g p) * v 0

variable {g : Tensor} {E : Tetrad} {R Λ M : ℝ} {p : V}

theorem local_mink (h : Data g E R Λ) (hp : p ∈ cone R) (v w : V) :
    mink (localize g E p v) (localize g E p w) = Frame.inner g p (flat v) (flat w) := by
  change eta (project g E p (flat v)) (project g E p (flat w)) = _
  rw [← h.isometry hp,h.restore hp,h.restore hp]

theorem local_realize (h : Data g E R Λ) (hp : p ∈ cone R) (x : V) :
    localize g E p (realize E p x) = x := congrArg vec (co_push h hp (flat x))

theorem realize_local (h : Data g E R Λ) (hp : p ∈ cone R) (x : V) :
    realize E p (localize g E p x) = x := push_co h hp x

theorem facing {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X} {Φ : V → X}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (h : Energy.Context (dev.pullbackMetric Φ) E R Λ)
    (hc : clearance (dev.pullbackMetric Φ) R Λ) :
    Facing (dev.pullbackMetric Φ) E R Λ := by
  let g := dev.pullbackMetric Φ
  refine ⟨hc,?_,?_,fun p hp => (W.lapse_bounds p hp).2,?_⟩
  · intro p hp
    have he := local_mink h.toData hp (vec (normal (g p))) (vec (normal (g p)))
    exact he.trans (h.normal_unit p hp)
  · intro p hp
    have he : north g E p 0 = -Frame.inner g p (E p 0) (normal (g p)) := by
      change project g E p (normal (g p)) 0 = _
      rw [← inner_time,h.toData.symm hp]
    rw [he]
    exact h.frame.boost p hp
  intro p hp v
  have he := local_mink h.toData hp v (vec (normal (g p)))
  exact (congrArg Neg.neg he).trans (Energy.normal_flux W hp (flat v))

theorem Facing.vertical (b : Facing g E R Λ) (h : Data g E R Λ) (hp : p ∈ cone R)
    (h0 : space p = 0) :
    forward (localize g E p timeUnit) ∧ (2*Λ^2)⁻¹ ≤ localize g E p timeUnit 0 := by
  apply clock_lower h.positive _ (b.unit _ hp) (b.time _ hp)
  · rw [b.reading _ hp,show timeUnit 0 = 1 from d_at 0 0 |>.trans (ite_eq_left rfl),mul_one]
    exact (b.bounds p hp).1
  rw [local_mink h hp]
  change Frame.inner g p (flat (d 0)) (flat (d 0)) ≤ _
  rw [flat_d]
  simpa [Frame.inner,Matrix.mulVec,dotProduct] using b.clear.1 p hp h0

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
