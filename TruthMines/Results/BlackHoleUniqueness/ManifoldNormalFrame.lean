module

public import TruthMines.Results.BlackHoleUniqueness.ManifoldCurvatureDerivative
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.NormalFrame
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Point-normal tangent frames for a smooth real four-manifold

A prescribed tangent value extends to a smooth field with zero whole covariant
derivative at the chosen point. A frame made this way need not be orthonormal
nearby; the full Gram matrix varies there, with zero first derivative at
the base point. This permits genuine first-order changes of frame.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
namespace TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- A freely prescribed tangent vector has a local smooth extension with
vanishing *entire* covariant derivative at the chosen point. This does not
assume local parallel fields on a curved manifold. -/
theorem exists_normal_extension (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) (u : TangentSpace I₄ p) :
    ∃ X : PseudoRiemannianMetric.TangentField I₄ M, X p = u ∧ D X p = 0 ∧
      ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) c.source :=
  TruthMines.Core.Geometry.Lorentzian.NormalFrame.exists_normal_extension D c hc hp u

/-- A normal pair of extensions makes the whole metric first jet vanish. -/
theorem pairField_zero_firstJet (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D)
    {p : M} (X Y : PseudoRiemannianMetric.TangentField I₄ M)
    (hX : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p) (hY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p)
    (zX : D X p = 0) (zY : D Y p = 0) : HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (g.pairField X Y) p 0 :=
  TruthMines.Core.Geometry.Lorentzian.NormalFrame.pairField_zero_firstJet g D hg X Y hX hY zX zY

open scoped Matrix.Norms.Operator
local notation "Mat₄" => Matrix (Fin 4) (Fin 4) ℝ

omit [IsManifold I₄ ∞ M] in
theorem inverse_matrix_zero_jet {p : M} (G : M → Mat₄) (hu : IsUnit (G p))
    (h : ∀ i j : Fin 4, HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (fun q => G q i j) p 0)
    (i j : Fin 4) : HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (fun q => (G q)⁻¹ i j) p 0 :=
  TruthMines.Core.Geometry.Lorentzian.NormalFrame.inverse_matrix_zero_jet G hu h i j

/-- No multiplication/differentiation of a frame identity valid at just one
point: the columns remain a genuine basis nearby, and the inverse Gram matrix
may vary there, but its first jet vanishes at the base point. -/
theorem moving_frame_metric (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D)
    {p : M} (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (F : Fin 4 → PseudoRiemannianMetric.TangentField I₄ M)
    (hb : ∀ i, F i p = b i)
    (hf : ∀ i, MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (F i q)) p)
    (hz : ∀ i, D (F i) p = 0) :
    let G : M → Mat₄ := fun q i j => g.form q (F i q) (F j q)
    (∀ᶠ q in 𝓝 p, ∃ B : Module.Basis (Fin 4) ℝ (TangentSpace I₄ q), ∀ i, B i = F i q) ∧
      ∀ i j : Fin 4, HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (fun q => (G q)⁻¹ i j) p 0 :=
  TruthMines.Core.Geometry.Lorentzian.NormalFrame.moving_frame_metric g D hg b F hb hf hz

end TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
