module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.ChartFirstChern
public import TruthMines.Core.Geometry.Hodge.ChernWeil.HolomorphicBundleCharts
public import Mathlib.Algebra.Algebra.RestrictScalars

/-!
# Hodge type of the geometric Chern character

The target uses the genuine de Rham character of a finite-rank native
holomorphic bundle over a compact complex manifold. See Demailly,
*Complex Analytic and Differential Geometry*, Chapter V, Theorem 12.4,
and Melrose, *Chern Character*, Proposition 45.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge

open Bundle
open scoped ContDiff Manifold

noncomputable section

variable (E M κ : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M]
  [Fintype κ] [DecidableEq κ] (V : M → Type*)
  [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)]

/-- Unproved target: every existing degree-`2n` Chern character component
of the same native holomorphic bundle has a closed type-`(n,n)` representative. -/
def nativeHolomorphicChernTypesStatement : Prop := by
  letI (x : M) : AddCommGroup (V x) := Module.addCommMonoidToAddCommGroup ℂ
  letI (x : M) : Module ℝ (V x) := Module.restrictScalars ℝ ℂ (V x)
  letI (x : M) : IsScalarTower ℝ ℂ (V x) := IsScalarTower.restrictScalars ℝ ℂ (V x)
  letI : IsManifold 𝓘(ℝ,E) ∞ M := isManifold_real_of_complex
  letI : VectorBundle ℝ (κ → ℂ) V := nativeVectorBundleRealification (V := V)
  letI : ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E) := nativeSmoothBundleRealification
  exact ∀ n : ℕ, ∃ α : ↥(closedForms (E := E) (M := M) (2 * n)),
    α.val.HasHodgeType n ∧
      deRhamClass α = bundleChernCharacterComponent (E := E) (κ := κ) (V := V) n

end
end TruthMines.Core.Geometry.Hodge
