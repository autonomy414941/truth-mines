/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineBoundary
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticTotallyGeodesicBoundary
import TruthMines.Core.Geometry.Frobenius.IntegralManifold

/-! # Constancy of the actual horizon lapse magnitude

The true static Hessian vanishes on the horizon, so the ambient
squared lapse-gradient norm has zero differential there. Its actual
restriction to each connected boundary component is constant.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M

/-- The native squared surface gravity is constant on each genuine
connected component of the boundary. -/
theorem staticBoundaryMagnitude_component_const (S : CompactOrientedStaticDeSitterTriple M)
    (p₀ : H) (p : H) (hp : p∈connectedComponent p₀) :
    StaticEigenlineCover.boundaryMagnitude S p.1 =
      StaticEigenlineCover.boundaryMagnitude S p₀.1 := by
  let B := riemannianGrad S.g S.V
  let E := S.g.pairField B B
  let e : H→ℝ := E ∘ staticBoundaryInclusion
  have hEs : ContMDiff I3 𝓘(ℝ,ℝ) ∞ E := by
    intro q
    exact (Bundle.contMDiffAt_section q).mp
      ((S.g.smooth_form q).clm_bundle_apply₂ (S.gradV_smooth q) (S.gradV_smooth q))
  have hes : ContMDiff I2 𝓘(ℝ,ℝ) ∞ e := hEs.comp staticBoundaryInclusion_smooth
  have he0 (q : H) : mvfderiv I2 e q=0 := by
    ext v
    rw [zero_apply]
    change mvfderiv I2 (E ∘ staticBoundaryInclusion) q v=0
    rw [staticBoundaryScalarRate_composition E q v ((hEs q).mdifferentiableAt (by simp))]
    have hb := (S.gradV_smooth q.1).mdifferentiableAt (by simp)
    have hc := S.cov_compatible q.1 B B hb hb (staticBoundaryDifferential q v)
    change mvfderiv I3 E q.1 (staticBoundaryDifferential q v) =
      S.g.form q.1 (S.cov B q.1 (staticBoundaryDifferential q v)) (B q.1)+
      S.g.form q.1 (S.cov B q.1 (staticBoundaryDifferential q v)) (B q.1) at hc
    rw [hc,staticBoundary_grad_cov_zero S q.2 (staticBoundaryDifferential q v),
      map_zero,zero_apply,zero_add]
  let : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace StaticBoundaryEuc H
  have he := TruthMines.Core.Geometry.Frobenius.const_of_mfderiv_eq_zero
    isOpen_connectedComponent isConnected_connectedComponent.isPreconnected
    (fun q _ => (hes q).mdifferentiableAt (by simp))
    (fun q _ => he0 q) p hp p₀ mem_connectedComponent
  exact congrArg Real.sqrt he

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
