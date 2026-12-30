module

public import TruthMines.Core.Geometry.Lorentzian.ChartFrame

/-!
# Continuous Lorentzian metrics and proper extensions

The continuous analogue of the existing smooth Lorentzian metric on Mathlib's
actual tangent bundle, with the same mostly-positive sign and index-one
condition. No differentiability of the extension metric is assumed.
Coordinate components use the actual fields of the maximal smooth atlas.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Bundle
open scoped ContDiff Manifold

namespace TruthMines.Core.Geometry.Lorentzian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
variable (I : ModelWithCorners ℝ E H)
variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The continuous symmetric nondegenerate covariant metric of Lorentzian index one. -/
structure ContinuousLorentzianMetric where
  form : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  continuous_form :
    Continuous (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (form x))
  symmetric : ∀ (x : M) (u v : TangentSpace I x), form x u v = form x v u
  nondegenerate : ∀ x : M, Function.Injective (form x)
  index_one : ∀ x : M, ∃ t : TangentSpace I x, form x t t = -1 ∧
    ∀ u : TangentSpace I x, form x t u = 0 → u ≠ 0 → 0 < form x u u

variable {I M}

/-- A proper continuous Lorentzian extension of a smooth Lorentzian manifold by a
smooth injective open isometry into a connected Hausdorff manifold. -/
structure IsProperC0Extension (g : LorentzianMetric I M)
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H N]
    [IsManifold I ∞ N] [ConnectedSpace N]
    (g_ext : ContinuousLorentzianMetric I N) (ι : M → N) : Prop where
  smooth_emb : ContMDiff I I ∞ ι
  injective : Function.Injective ι
  isOpenMap : IsOpenMap ι
  proper_range : Set.range ι ≠ Set.univ
  isometry : ∀ (x : M) (u v : TangentSpace I x),
    g_ext.form (ι x) (mfderiv I I ι x u) (mfderiv I I ι x v) = g.form x u v

namespace ContinuousLorentzianMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Actual chart entries of the continuous tensor against a given coordinate vector family. -/
def chartComponents {ι : Type*} (g : ContinuousLorentzianMetric 𝓘(ℝ,E) X)
    (c : OpenPartialHomeomorph X E) (b : ι → E) : E → Matrix ι ι ℝ := fun y i j =>
  let x := c.symm y
  g.form x (AtlasChart.field c (b i) x) (AtlasChart.field c (b j) x)

end ContinuousLorentzianMetric

end TruthMines.Core.Geometry.Lorentzian
