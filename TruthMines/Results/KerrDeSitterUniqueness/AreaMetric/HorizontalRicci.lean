module

public import TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlockCalculus

public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
import Mathlib.Tactic

/-! # Horizontal Ricci entries of a genuine circular spacetime

This keeps the full two-by-two horizontal block. The two-dimensional
scalar curvature alone would lose the trace-free Einstein constraints. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Matrix BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

abbrev orbitD (a : OrbitSlot) (f : OrbitPlane→ℝ) (p : OrbitPlane) :=
  (fderiv ℝ f p) (planarBasis a)

abbrev horizontalΓ (Q : OrbitPlane→OrbitMatrix) (p : OrbitPlane) :=
  baseΓ (Q p)⁻¹ (firstBlock Q p)

def cyclicShape (G : OrbitPlane→OrbitMatrix) (p : OrbitPlane) (b i j : OrbitSlot) : ℝ :=
  (1/2:ℝ)*∑ k, ((G p)⁻¹) b k*(firstBlock G p) i j k

def horizontalRic (Q : OrbitPlane→OrbitMatrix) (p : OrbitPlane) (i j : OrbitSlot) : ℝ :=
  ∑ a, (orbitD a (fun y=>horizontalΓ Q y a i j) p -
    orbitD i (fun y=>horizontalΓ Q y a a j) p +
    ∑ b, (horizontalΓ Q p b i j * horizontalΓ Q p a a b -
      horizontalΓ Q p b a j * horizontalΓ Q p a i b))

/-- Native Ricci equals the intrinsic two-dimensional coordinate Ricci
plus the derivative and quadratic terms of the cyclic shape operators. -/
theorem horizontalRicci_split (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hm : g.Compatible D) (ht : D.torsion=0)
    (hr : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun U)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c∈IsManifold.maximalAtlas I₀ ∞ X)
    {Q G : OrbitPlane→OrbitMatrix} {U : Set OrbitPlane} (reg : RegularBlocks Q G U)
    {p : X} (hp : p∈c.source) (hy : proj (c p)∈U)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q G)
    (hd : ∀ a i j, DifferentiableAt ℝ (fun y=>orbitBlockChristoffel Q G y a i j) (proj (c p)))
    (i j : OrbitSlot) :
    let y:=proj (c p)
    CurvatureOperator.ricciTensor D hr ht p (coordinateField c (.inl j) p)
      (coordinateField c (.inl i) p) =
      horizontalRic Q y i j + ∑ a, (-orbitD i (fun x=>cyclicShape G x a j a) y +
        ∑ b, (horizontalΓ Q y b i j*cyclicShape G y a b a -
          cyclicShape G y b j a*cyclicShape G y a i b)) := by
  dsimp only
  rw [native_ricci_all_blocks g D hm ht hr c hc reg hp hy hrep hd]
  simp [Fintype.sum_sum_type,Fin.sum_univ_two,horizontalRic,horizontalΓ,baseΓ,cyclicShape,
    orbitD,orbitSlotDerivative,orbitBlockChristoffel,blockSymbol]
  <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
