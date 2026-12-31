module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Real scalar restriction of native holomorphic bundles

The same topological charts and bundle trivializations give real smooth
structures. The real transition operators are the ordinary restrictions
of the complex-linear operators on their common domains.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V]

omit [∀ (x : M), TopologicalSpace (V x)] [FiberBundle F V] in
private theorem nativeTrivializationRealLinear (e : Trivialization F (π F V)) [e.IsLinear ℂ] :
    e.IsLinear ℝ := by
  constructor
  intro x hx
  refine ⟨(e.linear (R := ℂ) hx).map_add, ?_⟩
  intro r y
  simpa only [algebraMap_smul ℂ] using (e.linear (R := ℂ) hx).map_smul (algebraMap ℝ ℂ r) y

omit [∀ (x : M), TopologicalSpace (V x)] [∀ (x : M), IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] in
private theorem coordChangeL_real_eq (e e' : Trivialization F (π F V))
    [e.IsLinear ℂ] [e'.IsLinear ℂ] [e.IsLinear ℝ] [e'.IsLinear ℝ]
    {x : M} (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    (e.coordChangeL ℝ e' x : F →L[ℝ] F) =
      (e.coordChangeL ℂ e' x : F →L[ℂ] F).restrictScalars ℝ := by
  ext y
  change e.coordChangeL ℝ e' x y = e.coordChangeL ℂ e' x y
  exact (e.coordChangeL_apply (R := ℝ) e' hx y).trans
    (e.coordChangeL_apply (R := ℂ) e' hx y).symm

/-- Restrict the scalar field of a vector bundle without changing its atlas. -/
theorem nativeVectorBundleRealification [VectorBundle ℂ F V] : VectorBundle ℝ F V where
  trivialization_linear' e := nativeTrivializationRealLinear e
  continuousOn_coordChange' := by
    intro e e' he he'
    let _ : e.IsLinear ℝ := nativeTrivializationRealLinear e
    let _ : e'.IsLinear ℝ := nativeTrivializationRealLinear e'
    let L : (F →L[ℂ] F) →L[ℝ] (F →L[ℝ] F) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ F F ℝ ℝ).toContinuousLinearMap
    have h := L.continuous.comp_continuousOn (VectorBundle.continuousOn_coordChange' (R := ℂ) e e')
    exact h.congr (fun x hx => coordChangeL_real_eq e e' hx)

/-- Complex manifold regularity implies real regularity in the same charts. -/
theorem nativeRealSmoothOn_of_complex {E D N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D]
    [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace D N]
    {n : ℕ∞ω} {f : M → N} {s : Set M}
    (hf : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,D) n f s) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,D) n f s := by
  intro x hx
  have h := contMDiffWithinAt_iff.mp (hf x hx)
  exact contMDiffWithinAt_iff.mpr ⟨h.1, h.2.restrict_scalars ℝ⟩

omit [∀ (x : M), IsScalarTower ℝ ℂ (V x)] in
/-- Restrict the scalar field of the actual smooth transition operators. -/
theorem nativeSmoothBundleRealification {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [ChartedSpace E M] {n : ℕ∞ω}
    [VectorBundle ℂ F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle n F V 𝓘(ℂ,E)] :
    ContMDiffVectorBundle n F V 𝓘(ℝ,E) := by
  constructor
  intro e e' he he'
  let L : (F →L[ℂ] F) →L[ℝ] (F →L[ℝ] F) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ F F ℝ ℝ).toContinuousLinearMap
  have hc := contMDiffOn_coordChangeL (IB := 𝓘(ℂ,E)) (n := n) e e'
  have h := (L.contMDiff.contMDiffOn (s := univ)).comp (nativeRealSmoothOn_of_complex hc)
    (mapsTo_univ _ _)
  exact h.congr (fun x hx => coordChangeL_real_eq e e' hx)

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [ChartedSpace E M] {n : ℕ∞ω}

/-- Restrict the manifold scalar field, keeping the whole charted space. -/
theorem isManifold_real_of_complex [IsManifold 𝓘(ℂ,E) n M] :
    IsManifold 𝓘(ℝ,E) n M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have hh := (contDiffGroupoid n (𝓘(ℂ,E))).compatible he he'
  exact hh.1.restrict_scalars ℝ

end Atlas

end
end TruthMines.Core.AlgebraicGeometry.Hodge
