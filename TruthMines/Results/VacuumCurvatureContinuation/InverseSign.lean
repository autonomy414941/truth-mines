module

public import TruthMines.Results.VacuumCurvatureContinuation.Handedness

/-! # Positive determinant in both directions -/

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

def orient (f : V → V) (x : V) : ℝ := LinearMap.det (fderiv ℝ f x).toLinearMap

theorem orient_comp {f g : V → V} {x : V} (hf : DifferentiableAt ℝ f (g x))
    (hg : DifferentiableAt ℝ g x) :
    orient (f ∘ g) x = orient f (g x) * orient g x := by
  unfold orient
  rw [fderiv_comp x hf hg]
  exact LinearMap.det_comp _ _

namespace Change
variable {S : Set V} {f : V → V} (h : Change S f)

theorem inv_direct (hd : direct S f) : direct h.homeo.target h.homeo.symm := by
  intro y hy
  have hm : h.homeo.symm y ∈ S := h.homeo.map_target hy
  have he : f ∘ h.homeo.symm =ᶠ[𝓝 y] id :=
    (h.homeo.open_target.eventually_mem hy).mono fun _ hz => h.homeo.right_inv hz
  have hc := orient_comp ((h.smooth _ hm).differentiableAt (by simp))
    ((h.inv_smooth hy).differentiableAt (by simp))
  have ho : orient (f ∘ h.homeo.symm) y = 1 := by
    unfold orient
    rw [he.fderiv_eq,fderiv_id]
    exact map_one (LinearMap.det : Module.End ℝ V →* ℝ)
  rw [ho] at hc
  change 0 < orient h.homeo.symm y
  exact pos_of_mul_pos_right (hc ▸ zero_lt_one : 0 < orient f (h.homeo.symm y) *
    orient h.homeo.symm y) (hd _ hm).le

end Change

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
