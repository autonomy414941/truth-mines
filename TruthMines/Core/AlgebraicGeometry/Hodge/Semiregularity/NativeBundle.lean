module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.ChernConnection
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.HolomorphicChernTypes

/-!
# Semiregularity for a native holomorphic bundle on a compact manifold

A finite weighted atlas exists by compactness. It supplies a Chern
connection with all the conclusions of the small-extension theorem,
using the trace to the truncated smooth de Rham complex. The
deformation problem here is the quotient of the endomorphism corner
by positive holomorphic degree.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle Semiregularity Semiregularity.Forms
open scoped Manifold ContDiff TensorProduct

universe u v

namespace Semiregularity.ProjectedConnection

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℂ,E) ∞ M] [Fintype ι] [DecidableEq ι]
  (c : ProjectedConnection E M ι)

/-- The complete small-extension property with geometric trace. -/
def SemiregularityStatement : Prop :=
  ∀ {B : Type u} {C : Type v} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    {m : Ideal C} {q : B →ₐ[ℂ] C} {y : C ⊗[ℂ] c.summand.End},
    Function.Surjective q → Small (m.comap q) (RingHom.ker q) → c.pair.MaurerCartan m y →
    ∃ o : ((RingHom.ker q).restrictScalars ℂ) ⊗[ℂ] c.pair.lieQuotient.H 2,
      (∀ {x : B ⊗[ℂ] c.summand.End} (a : c.pair.Lift (m.comap q) (RingHom.ker q) x),
        q.toLinearMap.rTensor c.summand.End x - y ∈ coefficients (⊤ : Ideal C) c.pair.I →
        a.obstructionTensor = o) ∧
      (o = 0 ↔ ∃ x : B ⊗[ℂ] c.summand.End, c.pair.MaurerCartan (m.comap q) x ∧
        q.toLinearMap.rTensor c.summand.End x = y) ∧
      ∀ k, (c.sigma k).lTensor ((RingHom.ker q).restrictScalars ℂ) o = 0

theorem semiregularity : c.SemiregularityStatement := by
  intro B C _ _ _ _ m q y hq h hy
  obtain ⟨o,ho,he,_⟩ := Pair.small_extension hq h hy
  refine ⟨o,ho,he,?_⟩
  intro k
  obtain ⟨x,hx,hxy⟩ := coefficients.lift q hq hy.1
  have h' := c.pair.lift_of_reduction q hq h hx (by rwa [hxy])
  rw [← ho h' (by rw [hxy,sub_self]; exact Submodule.zero_mem _)]
  exact c.sigma_obstruction h' k

end Semiregularity.ProjectedConnection

variable (E M κ : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M]
  [Fintype κ] [DecidableEq κ] (V : M → Type*)
  [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)]

/-- The real smooth bundle structures are induced by the holomorphic data. -/
def nativeSemiregularityStatement : Prop := by
  letI (x : M) : AddCommGroup (V x) := Module.addCommMonoidToAddCommGroup ℂ
  letI (x : M) : Module ℝ (V x) := Module.restrictScalars ℝ ℂ (V x)
  letI (x : M) : IsScalarTower ℝ ℂ (V x) := IsScalarTower.restrictScalars ℝ ℂ (V x)
  letI : IsManifold 𝓘(ℝ,E) ∞ M := isManifold_real_of_complex
  letI : VectorBundle ℝ (κ → ℂ) V := nativeVectorBundleRealification (V := V)
  letI : ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E) := nativeSmoothBundleRealification
  classical
  exact ∃ (s : Finset M) (c : WeightedBundleCharts (E := E) (κ := κ) V ↥s),
    ProjectedConnection.SemiregularityStatement.{u,v} c.chernConnection

/-- A compact Hausdorff complex manifold and a finite-rank native
holomorphic bundle provide a presentation satisfying geometric
semiregularity, with no choice of atlas required from the caller. -/
theorem nativeSemiregularity : nativeSemiregularityStatement E M κ V := by
  unfold nativeSemiregularityStatement
  let _ (x : M) : AddCommGroup (V x) := Module.addCommMonoidToAddCommGroup ℂ
  let _ (x : M) : Module ℝ (V x) := Module.restrictScalars ℝ ℂ (V x)
  let _ (x : M) : IsScalarTower ℝ ℂ (V x) := IsScalarTower.restrictScalars ℝ ℂ (V x)
  let _ : IsManifold 𝓘(ℝ,E) ∞ M := isManifold_real_of_complex
  let _ : VectorBundle ℝ (κ → ℂ) V := nativeVectorBundleRealification (V := V)
  let _ : ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E) := nativeSmoothBundleRealification
  classical
  obtain ⟨s, ⟨c⟩⟩ := exists_weightedBundleCharts (E := E) (κ := κ) (V := V)
  exact ⟨s,c,c.chernConnection.semiregularity⟩

end TruthMines.Core.AlgebraicGeometry.Hodge
