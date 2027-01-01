module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChartFirstChern
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.HodgeCircleType
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.HolomorphicBundleCharts
public import Mathlib.Algebra.Algebra.RestrictScalars

/-!
# Hodge type of the geometric first Chern class

This file proves the degree-two comparison for the first Chern form. The object is a native holomorphic bundle on a compact
complex manifold. Its smooth Chern class is the existing de Rham
character component, not a newly defined cohomology theory.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle
open scoped ContDiff Manifold

noncomputable section

variable (E M κ : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M]
  [Fintype κ] [DecidableEq κ] (V : M → Type*)
  [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)]

/-- The existing first Chern character component has a closed
representative of Hodge circle type (1,1), after restriction of
scalars of the given native holomorphic bundle. -/
def nativeHolomorphicFirstChernTypeStatement : Prop := by
  letI (x : M) : Module ℝ (V x) := Module.restrictScalars ℝ ℂ (V x)
  letI (x : M) : IsScalarTower ℝ ℂ (V x) := IsScalarTower.restrictScalars ℝ ℂ (V x)
  letI : IsManifold 𝓘(ℝ,E) ∞ M := isManifold_real_of_complex
  letI : VectorBundle ℝ (κ → ℂ) V := nativeVectorBundleRealification
  letI : ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E) := nativeSmoothBundleRealification
  exact ∃ alpha : ↥(closedForms (E := E) (M := M) 2),
    alpha.val.HasHodgeType 1 ∧
      deRhamClass alpha = bundleChernCharacterComponent (E := E) (κ := κ) (V := V) 1

/-- The degree-two Chern character component of a native holomorphic
bundle on a compact complex manifold has a closed representative of
Hodge type (1,1). The inherited Karoubi normalization is `1/(2πi)`;
changing to the opposite `i/(2π)` convention preserves the type. -/
theorem nativeHolomorphicFirstChernType :
    nativeHolomorphicFirstChernTypeStatement E M κ V := by
  unfold nativeHolomorphicFirstChernTypeStatement
  let _ (x : M) : Module ℝ (V x) := Module.restrictScalars ℝ ℂ (V x)
  let _ (x : M) : IsScalarTower ℝ ℂ (V x) := IsScalarTower.restrictScalars ℝ ℂ (V x)
  let _ : IsManifold 𝓘(ℝ,E) ∞ M := isManifold_real_of_complex
  let _ : VectorBundle ℝ (κ → ℂ) V := nativeVectorBundleRealification
  let _ : ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E) := nativeSmoothBundleRealification
  classical
  obtain ⟨s, ⟨c⟩⟩ := exists_weightedBundleCharts (E := E) (κ := κ) (V := V)
  exact ⟨c.holomorphicFirstChernClosedForm, c.holomorphicFirstChernClosedForm_type11,
    c.holomorphicFirstChernClosedForm_class.trans (bundleChernCharacterComponent_eq c 1).symm⟩

end
end TruthMines.Core.AlgebraicGeometry.Hodge
