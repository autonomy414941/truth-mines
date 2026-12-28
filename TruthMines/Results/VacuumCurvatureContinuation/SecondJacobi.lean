module

public import TruthMines.Results.VacuumCurvatureContinuation.FrameAction
import Mathlib.Tactic.Abel

/-! # Mixed second variation equations through the tidal matrix -/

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

namespace Family

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {f : Family g E} {r : Parcel}

def input (f : Family g E) (r : Parcel) : Input := (table g E (f.pos r),f.vel r)
def potential (f : Family g E) (r : Parcel) := operator (f.input r)
def curvatureTerm (f : Family g E) (k : Parcel) (r : Parcel) :=
  field (gauge g E) (f.pos r) (diff axis f.pos r) (diff k f.pos r)
def positionJet (f : Family g E) (i k : Parcel) := f.cov k (f.X i)
def speedJet (f : Family g E) (i k : Parcel) := f.cov k (f.J i)

theorem input_diff (h : Data g E R Λ) (hp : f.pos r ∈ cone R) :
    DifferentiableAt ℝ f.input r :=
  ((table_diff h hp).comp _ (f.pos_diff _)).prodMk (f.vel_diff r)

theorem potential_diff (h : Data g E R Λ) (hp : f.pos r ∈ cone R) :
    DifferentiableAt ℝ f.potential r :=
  (operator_smooth.differentiable (by simp) _).comp _ (input_diff h hp)

theorem inside_near (hp : f.pos r ∈ interior (cone R)) :
    ∀ᶠ q in 𝓝 r, f.pos q ∈ cone R :=
  f.pos_reg.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hp)

theorem tidal_eq (h : Data g E R Λ) (hr : f.active r) (hp : f.pos r ∈ cone R)
    (i : Parcel) : f.cov axis (f.J i) r = f.potential r (f.X i r) := by
  rw [accel hr,potential,input,tidal_action h hp,X,push_co h hp,speed hr]

theorem position_eq (h : Data g E R Λ) (hr : f.active r)
    (hp : f.pos r ∈ interior (cone R)) (i k : Parcel) :
    f.cov axis (f.positionJet i k) r = f.speedJet i k r + f.curvatureTerm k r (f.X i r) := by
  have he : f.cov axis (f.X i) =ᶠ[𝓝 r] f.J i := by
    filter_upwards [active_near hr,inside_near hp] with q hq hx
    exact jacobi h hq hx i
  rw [positionJet,commute hr (X_reg h (interior_subset hp) i),cov_eq he]
  rfl

theorem speed_eq (h : Data g E R Λ) (hr : f.active r)
    (hp : f.pos r ∈ interior (cone R)) (i k : Parcel) :
    f.cov axis (f.speedJet i k) r =
      f.potential r (diff k (f.X i) r) + diff k f.potential r (f.X i r) +
      f.link k r (f.potential r (f.X i r)) + f.curvatureTerm k r (f.J i r) := by
  have he : f.cov axis (f.J i) =ᶠ[𝓝 r] fun q => f.potential q (f.X i q) := by
    filter_upwards [active_near hr,inside_near hp] with q hq hx
    exact tidal_eq h hq hx i
  have hh := interior_subset hp
  rw [speedJet,commute hr (J_reg hr i),cov_eq he,cov,
    diff_apply (potential_diff h hh) ((X_reg h hh i).differentiableAt (by simp))]
  rfl

end Family

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
