module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.DeRham
public import TruthMines.Core.Geometry.Hodge.ChernWeil.ProjectorChern

/-!
# Naturality of the degree-four Chern character

Work with the normalized Chern–Weil class in the existing
smooth de Rham quotient. The same pullback acts on every
matrix entry.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {ι κ ν : Type*}


open SmoothFormMatrix

theorem pull_matrix_wedge [Fintype κ] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {k l : ℕ} (a : Matrix ι κ (SmoothForm F N k)) (b : Matrix κ ν (SmoothForm F N l)) :
    (wedge a b).map (pull hf (k+l)) = wedge (a.map (pull hf k)) (b.map (pull hf l)) := by
  ext1 i j
  simp only [Matrix.map_apply, wedge_apply, map_sum, pull_wedge]

omit [FiniteDimensional ℝ F] in
theorem pull_matrix_d (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {k : ℕ} (a : Matrix ι κ (SmoothForm F N k)) :
    (exteriorDerivative a).map (pull hf (k+1)) = exteriorDerivative (a.map (pull hf k)) :=
  by
    ext1 i j
    simp only [Matrix.map_apply, exteriorDerivative_apply, pull_d]

omit [FiniteDimensional ℝ F] in
theorem pull_matrix_trace [Fintype ι] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {k : ℕ} (a : Matrix ι ι (SmoothForm F N k)) :
    pull hf k (Matrix.trace a) = Matrix.trace (a.map (pull hf k)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]

variable [Fintype ι] [DecidableEq ι]

private theorem trace_four (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) :
    projectorCurvatureForm p 2 =
      let u := wedge (exteriorDerivative p) (exteriorDerivative p)
      Matrix.trace (wedge p (wedge u u)) := by
  apply DirectSum.of_injective (β := SmoothForm E M) 4
  calc
    _ = Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * 2)) :=
      of_projectorCurvatureForm hp 2
    _ = _ := by
      rw [pow_mul, pow_two, pow_two, ← ofHomogeneous_wedge, ← ofHomogeneous_wedge,
        ← ofHomogeneous_wedge]
      let u := wedge (exteriorDerivative p) (exteriorDerivative p)
      let t := wedge p (wedge u u)
      simp only [Matrix.trace, Matrix.diag, ofHomogeneous_apply]
      change (∑ i, DirectSum.of (SmoothForm E M) 4 (t i i)) =
        DirectSum.of (SmoothForm E M) 4 (∑ i, t i i)
      exact (map_sum (DirectSum.of (SmoothForm E M) 4) (fun i => t i i) Finset.univ).symm

omit [DecidableEq ι] in
theorem pull_projector (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {p : Matrix ι ι (SmoothForm F N 0)} (hp : wedge p p = p) :
    wedge (p.map (pull hf 0)) (p.map (pull hf 0)) = p.map (pull hf 0) := by
  rw [← pull_matrix_wedge hf p p, hp]

theorem pull_curvature_four (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {p : Matrix ι ι (SmoothForm F N 0)} (hp : wedge p p = p) :
    pull hf 4 (projectorCurvatureForm p 2) =
      projectorCurvatureForm (p.map (pull hf 0)) 2 := by
  rw [trace_four p hp, trace_four _ (pull_projector hf hp)]
  dsimp only
  rw [pull_matrix_trace, pull_matrix_wedge, pull_matrix_wedge, pull_matrix_wedge, pull_matrix_d]

omit [FiniteDimensional ℝ F] in
theorem pull_const (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (c : ℂ) :
    pull hf 0 (constantZeroForm c) = constantZeroForm c := by
  apply SmoothForm.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change (constantZeroForm (E := F) c).field (f x) _ = (constantZeroForm (E := E) c).field x v
  rw [constantZeroForm_apply, constantZeroForm_apply]

private theorem ch₂_value (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) :
    (projectorChernClosedForm p hp 2).val =
      (constantZeroForm (chernNormalization 2)).wedge (projectorCurvatureForm p 2) := by
  apply DirectSum.of_injective (β := SmoothForm E M) 4
  calc
    _ = smoothExteriorConstants (chernNormalization 2) *
        Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * 2)) :=
      of_projectorChernClosedForm p hp 2
    _ = _ := by
      symm
      calc
        _ = DirectSum.of (SmoothForm E M) 0 (constantZeroForm (chernNormalization 2)) *
            DirectSum.of (SmoothForm E M) (2 * 2) (projectorCurvatureForm p 2) :=
          (smoothExterior_of_mul (constantZeroForm (chernNormalization 2))
            (projectorCurvatureForm p 2)).symm
        _ = _ := by rw [of_projectorCurvatureForm hp 2, smoothExteriorConstants_apply]

theorem pull_ch₂ (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (p : Matrix ι ι (SmoothForm F N 0)) (hp : wedge p p = p) :
    drPull hf 4 (projectorChernClass p hp 2) =
      projectorChernClass (p.map (pull hf 0)) (pull_projector hf hp) 2 := by
  rw [projectorChernClass_eq, projectorChernClass_eq, drPull_class]
  apply congrArg deRhamClass
  apply Subtype.ext
  change pull hf 4 (projectorChernClosedForm p hp 2).val = _
  rw [ch₂_value, ch₂_value, pull_wedge hf _ (projectorCurvatureForm p 2), pull_const,
    pull_curvature_four hf hp]

end

end TruthMines.ElevenTwist
