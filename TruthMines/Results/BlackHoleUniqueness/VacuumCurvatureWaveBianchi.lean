module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
public import TruthMines.Results.BlackHoleUniqueness.ManifoldCurvatureCyclic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Abel

/-! # Differentiating the actual differential Bianchi identity -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
open TruthMines.BlackHoleUniqueness
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumCurvatureWave.BianchiHessian
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
variable (g : PseudoRiemannianMetric I₄ M)
variable (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
variable (hg : g.Compatible D)
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U) (ht : D.torsion = 0)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M

include hg in
/-- The cyclic identity for the true covariant derivative of curvature. -/
theorem firstCyclic {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (T X Y Z : Fld)
    (hT : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (T q)) U) (hX : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) U)
    (hY : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Y q)) U) (hZ : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Z q)) U) :
    firstOnFields D hs ht T X Y Z p + firstOnFields D hs ht X Y T Z p +
      firstOnFields D hs ht Y T X Z p = 0 := by
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have d (A : Fld) (hA : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (A q)) U) : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (A q)) p :=
    ((hA p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  exact ManifoldCurvatureDerivative.covariant_second_bianchi g D hg ht c hc (mem_chart_source Vec4 p)
    T X Y Z (d T hT) (d X hX) (d Y hY) (d Z hZ)

include hg in
/-- The cyclic identity after one more covariant differentiation, including all
corrections for the actual test fields. -/
theorem secondCyclic {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (S T X Y Z : Fld)
    (hS : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (S q)) U) (hT : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (T q)) U) (hX : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) U)
    (hY : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Y q)) U) (hZ : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Z q)) U) :
    secondOnFields D hs ht S T X Y Z p + secondOnFields D hs ht S X Y T Z p +
      secondOnFields D hs ht S Y T X Z p = 0 := by
  let a := firstOnFields D hs ht T X Y Z
  let b := firstOnFields D hs ht X Y T Z
  let c := firstOnFields D hs ht Y T X Z
  have d (A : Fld) (hA : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (A q)) U) : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (A q)) p :=
    ((hA p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have sm := firstOnFields_contMDiffOn D hs ht o
  have sa := sm T X Y Z hT hX hY hZ
  have sb := sm X Y T Z hX hY hT hZ
  have sc := sm Y T X Z hY hT hX hZ
  have e : (a+b+c) =ᶠ[𝓝 p] (0 : Fld) := by
    filter_upwards [o.mem_nhds hp] with q hq
    exact firstCyclic g D hg hs ht o hq T X Y Z hT hX hY hZ
  have op := D.isCovariantDerivativeOn.congr_of_eventuallyEq (d (a+b+c) ((sa.add_section sb).add_section sc))
    (mdifferentiableAt_zeroSection ..) Filter.univ_mem e
  change D (a+b+c) p = D (0 : Fld) p at op
  rw [D.isCovariantDerivativeOnUniv.zero,D.isCovariantDerivativeOnUniv.add (d (a+b) (sa.add_section sb)) (d c sc),
    D.isCovariantDerivativeOnUniv.add (d a sa) (d b sb)] at op
  have zero : along D S a p + along D S b p + along D S c p = 0 := by
    exact congrArg (fun f : TangentSpace I₄ p →L[ℝ] TangentSpace I₄ p => f (S p)) op
  let B := firstOnFields D hs ht
  have cyc := firstCyclic g D hg hs ht o hp
  have A := along_contMDiffOn D hs o
  have cT := cyc (along D S T) X Y Z (A S T hS hT) hX hY hZ
  have cX := cyc T (along D S X) Y Z hT (A S X hS hX) hY hZ
  have cY := cyc T X (along D S Y) Z hT hX (A S Y hS hY) hZ
  have cZ := cyc T X Y (along D S Z) hT hX hY (A S Z hS hZ)
  simp only [secondOnFields,Pi.sub_apply]
  dsimp only [a,b,c] at zero
  calc
    _ = (along D S (firstOnFields D hs ht T X Y Z) p + along D S (firstOnFields D hs ht X Y T Z) p +
      along D S (firstOnFields D hs ht Y T X Z) p) -
      (B (along D S T) X Y Z p + B X Y (along D S T) Z p + B Y (along D S T) X Z p) -
      (B T (along D S X) Y Z p + B (along D S X) Y T Z p + B Y T (along D S X) Z p) -
      (B T X (along D S Y) Z p + B X (along D S Y) T Z p + B (along D S Y) T X Z p) -
      (B T X Y (along D S Z) p + B X Y T (along D S Z) p + B Y T X (along D S Z) p) := by dsimp only [B]; abel
    _ = 0 := by dsimp only [B]; rw [zero,cT,cX,cY,cZ]; simp
end TruthMines.BlackHoleUniqueness.ManifoldVacuumCurvatureWave.BianchiHessian
