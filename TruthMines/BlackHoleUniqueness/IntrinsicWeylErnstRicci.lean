module

public import TruthMines.BlackHoleUniqueness.ManifoldCurvature
public import TruthMines.BlackHoleUniqueness.WeylErnstRicci
import TruthMines.BlackHoleUniqueness.WeylErnstPullback

/-!
# Vanishing of the intrinsic Ricci tensor in a Weyl–Papapetrou vacuum chart

The existing Ernst/quadrature theorem gives zero coordinate components. The
intrinsic trace identity and the chart tangent basis then show that the full
bilinear Ricci tensor vanishes. The metric need agree with the ansatz only
on a neighborhood. The inherited `IsWeylPapapetrouTripleOn` assumes smoothness
and nonvanishing on its stated domain, but requires the three potentials to
depend only on coordinates 1 and 2 throughout `Vec4`.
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

/-- The five actual Weyl–Papapetrou residual conditions at a point imply
vanishing of the entire bilinear geometric Ricci tensor. Equality with the
ansatz is local to a neighborhood, not imposed outside the chart. As in the
existing coordinate theorem, the potentials themselves are globally independent
of coordinates 0 and 3, not merely independent inside that neighborhood. -/
theorem ricciTensor4_weylPapapetrou_zero (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) {U V : Set Vec4} (hU : IsOpen U) (hpc : c p ∈ U) (hpV : c p ∈ V)
    {f w m : Vec4 → ℝ} (hrep : ∀ z ∈ U, metricInChart4 g c z = weylPapapetrouMetric4 f w m z)
    (hT : IsWeylPapapetrouTripleOn f w m V)
    (hf : wpErnstF f w (c p) = 0) (hw : wpErnstW f w (c p) = 0)
    (h12 : wpQuad12 f w m (c p) = 0) (hd : wpQuadDiff f w m (c p) = 0)
    (hs : wpQuadSum f w m (c p) = 0) : ricciTensor D (leviCivita_contMDiffOn g D hg ht) ht p = 0 := by
  let T := TangentSpace I₄ p
  let R := ricciTensor D (leviCivita_contMDiffOn g D hg ht) ht p
  obtain ⟨b, hb, _⟩ := exists_chartBasis4 c hc hp
  have onBasis (i j : Fin 4) : R (b i) (b j) = 0 := by
    rw [hb i,hb j]
    exact ((ricciTensor4_chart g D hg ht c hc hp i j).trans (ricci4_congr_open hU hrep hpc i j)).trans
      (ricci4_weylPapapetrou_eq_zero hT hpV hf hw h12 hd hs i j)
  have row (i : Fin 4) : (R (b i)).toLinearMap = 0 := b.ext (onBasis i)
  have eq : R.toLinearMap = 0 :=
    b.ext fun i => ContinuousLinearMap.ext fun y => DFunLike.congr_fun (row i) y
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun eq x

end TruthMines.BlackHoleUniqueness.ManifoldCurvature
