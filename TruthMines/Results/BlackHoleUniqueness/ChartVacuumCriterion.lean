module

public import TruthMines.Results.BlackHoleUniqueness.ManifoldCurvature
import TruthMines.Results.BlackHoleUniqueness.Calculus4
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Vacuum as the vanishing of the intrinsic Ricci tensor in a chart germ
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.BlackHoleUniqueness.ManifoldCurvature
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- The vacuum equation at a point is equivalent to the original sixteen Ricci
equations in any maximal smooth chart; components may be given by any local extension. -/
theorem ricci_zero_iff_coordinate_germ (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) {h : Sym2Field4} (hrep : metricInChart4 g c =ᶠ[𝓝 (c p)] h) :
    ricciTensor D (leviCivita_contMDiffOn g D hg ht) ht p = 0 ↔ ∀ i j, ricci4 h (c p) i j = 0 := by
  obtain ⟨U, hEq, hU, hpc⟩ := mem_nhds_iff.mp hrep
  let R := ricciTensor D (leviCivita_contMDiffOn g D hg ht) ht p
  obtain ⟨b,hb,_⟩ := exists_chartBasis4 c hc hp
  have comp (i j : Fin 4) : R (b i) (b j) = ricci4 h (c p) i j := by
    rw [hb i, hb j]
    exact (ricciTensor4_chart g D hg ht c hc hp i j).trans (ricci4_congr_open hU (fun _ hz => hEq hz) hpc i j)
  change R = 0 ↔ _
  constructor
  · intro hR i j
    rw [← comp, hR]
    rfl
  · intro hR
    apply ContinuousLinearMap.toBilinForm_injective
    apply (LinearMap.BilinForm.toMatrix b).injective
    ext i j
    simpa only [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
      zero_apply] using (comp i j).trans (hR i j)


end TruthMines.BlackHoleUniqueness.ManifoldCurvature
