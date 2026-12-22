module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Smooth semi-Riemannian and Lorentzian metrics

An indefinite metric is not an `InnerProductSpace` instance. It is a smooth section of the
bundle of continuous bilinear forms on the existing Mathlib tangent bundle. In any finite
dimension, the Lorentzian condition below gives one negative direction and positive definite
orthogonal complement. It does not choose a time orientation.
-/

@[expose] public section

open Bundle
open scoped ContDiff Manifold

namespace TruthMines.Core.Geometry.Lorentzian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
variable (I : ModelWithCorners ℝ E H)
variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth symmetric nondegenerate covariant `(0, 2)` tensor on a manifold. -/
structure PseudoRiemannianMetric where
  form : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  smooth_form :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (form x))
  symmetric : ∀ (x : M) (u v : TangentSpace I x), form x u v = form x v u
  nondegenerate : ∀ x : M, Function.Injective (form x)

/-- A smooth semi-Riemannian metric of index one, with the mostly-positive sign convention. -/
structure LorentzianMetric extends PseudoRiemannianMetric I M where
  index_one : ∀ x : M, ∃ t : TangentSpace I x, form x t t = -1 ∧
    ∀ u : TangentSpace I x, form x t u = 0 → u ≠ 0 → 0 < form x u u

namespace PseudoRiemannianMetric

variable {I M} (g : PseudoRiemannianMetric I M)

theorem eq_of_form_eq {x : M} {u v : TangentSpace I x}
    (h : ∀ z : TangentSpace I x, g.form x u z = g.form x v z) : u = v :=
  g.nondegenerate x (ContinuousLinearMap.ext h)

end PseudoRiemannianMetric

namespace LorentzianMetric

variable {I M} (g : LorentzianMetric I M)
variable {F K S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
variable [TopologicalSpace S] [ChartedSpace K S] [IsManifold J ∞ S]

/-- Lower an index after pulling the ambient metric back by the differential of a spatial
slice. For a spacelike slice the resulting covector is paired with the positive spatial
cometric in the wave symbol. No positivity is claimed for an arbitrary map `ι`. -/
noncomputable def sliceFlat (ι : S → M) (x : S) (w : TangentSpace J x) :
    TangentSpace J x →L[ℝ] ℝ :=
  (g.form (ι x) (mfderiv J I ι x w)).comp (mfderiv J I ι x)

end LorentzianMetric

end TruthMines.Core.Geometry.Lorentzian
