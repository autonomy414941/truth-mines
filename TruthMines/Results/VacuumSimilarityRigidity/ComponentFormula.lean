module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement
public import TruthMines.Results.VacuumSimilarityRigidity.CoordinateEstimate
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
import Mathlib.Tactic.Abel

/-! # Curvature, derivatives and products of the actual Christoffel symbols -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
open AtlasChart
variable {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
variable {e : OpenPartialHomeomorph M V} (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)

include he in
private theorem smooth_coordinates {y : V} (hy : y ∈ e.target) (Y : Fld)
    (dy : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) e.source) :
    ContDiffAt ℝ ∞ (fun x => mvfderiv I₄ e (e.symm x) (Y (e.symm x))) y := by
  have hp := e.map_target hy
  have h := AtlasConnection.coordinateVelocity_smooth e he hp Y
    ((dy _ hp).contMDiffAt (e.open_source.mem_nhds hp))
  exact (h.comp y (contMDiffAt_symm_of_mem_maximalAtlas he hy)).contDiffAt

include he in
private theorem field_regular (i : Fin 4) :
    ContMDiffOn I₄ (I₄).tangent ∞ (T% (chartFrame e i)) e.source :=
  fun _ hp => (chartFrame_smooth he i hp).contMDiffWithinAt

include he in
theorem component_regular (a b i j : Fin 4) {y : V} (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ (component hs ht e a b i j) y := by
  let F := chartFrame e
  have hR := riemannOnFields_contMDiffOn D hs ht e.open_source (F i) (F j) (F b)
    (field_regular he i) (field_regular he j) (field_regular he b)
  have h := smooth_coordinates he hy _ hR
  exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp y h

def symbolVec (D : Conn) (e : OpenPartialHomeomorph M V) (i b : Fin 4) (y : V) :=
  connectionSymbol axes e D (e.symm y) (axes b) (axes i)

include he hs in
theorem symbol_regular (i b : Fin 4) {y : V} (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ (symbolVec D e i b) y := by
  let Y := along D (chartFrame e i) (chartFrame e b)
  have dY : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) e.source :=
    ((hs _ e.open_source).contMDiff (σ := chartFrame e b)
      (field_regular he b)).clm_bundle_apply (field_regular he i)
  apply (smooth_coordinates he hy Y dY).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hy] with x _
  exact connectionSymbol_basis axes e D (e.symm x) i b

include he hs in
theorem coefficients_regular (a i b : Fin 4) {y : V} (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ (coefficients D e a i b) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp y (symbol_regular hs he i b hy)

include he hs in
private theorem derivative_projection (a b i j : Fin 4) {y : V} (hy : y ∈ e.target) :
    (fderiv ℝ (symbolVec D e j b) y (axes i)) a =
      fderiv ℝ (coefficients D e a j b) y (axes i) := by
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj a
  change _ = fderiv ℝ (P ∘ symbolVec D e j b) y (axes i)
  rw [fderiv_comp y P.differentiableAt ((symbol_regular hs he j b hy).differentiableAt (by simp)),
    P.fderiv]
  rfl

private theorem product_projection (a b i j : Fin 4) (y : V) :
    connectionSymbol axes e D (e.symm y) (symbolVec D e j b y) (axes i) a =
    ∑ m, coefficients D e m j b y * coefficients D e a i m y := by
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj a
  let L := P.comp ((connectionSymbol axes e D (e.symm y)).flip (axes i))
  let v := symbolVec D e j b y
  change L v = _
  conv => lhs; rw [← axes.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- The classical coordinate expression to be integrated against tests. -/
def classicalCurvature (A : Symbols) (a b i j : Fin 4) (y : V) : ℝ :=
  fderiv ℝ (A a j b) y (axes i) - fderiv ℝ (A a i b) y (axes j) +
    ∑ m, (A m j b y * A a i m y - A m i b y * A a j m y)

include he in
theorem component_formula (a b i j : Fin 4) {y : V} (hy : y ∈ e.target) :
    component hs ht e a b i j y = classicalCurvature (coefficients D e) a b i j y := by
  have h := curvatureTensor_chart axes e he D hs ht (e.map_target hy)
    (axes i) (axes j) (axes b)
  rw [e.right_inv hy] at h
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj a
  have h' := congrArg P h
  rw [map_sub, map_add, map_sub] at h'
  change component hs ht e a b i j y =
    (fderiv ℝ (symbolVec D e j b) y (axes i)) a -
    (fderiv ℝ (symbolVec D e i b) y (axes j)) a +
    connectionSymbol axes e D (e.symm y) (symbolVec D e j b y) (axes i) a -
    connectionSymbol axes e D (e.symm y) (symbolVec D e i b y) (axes j) a at h'
  rw [h', derivative_projection hs he a b i j hy, derivative_projection hs he a b j i hy,
    product_projection, product_projection, classicalCurvature, Finset.sum_sub_distrib]
  abel

end TruthMines.Results.VacuumSimilarityRigidity
