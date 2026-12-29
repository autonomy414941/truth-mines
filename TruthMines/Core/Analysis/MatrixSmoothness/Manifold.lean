/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.MatrixSmoothness.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! # Componentwise determinant and inverse smoothness on manifolds

Apply the ordinary matrix calculus in the native finite product
model using Mathlib's entrywise smoothness equivalence.
-/

@[expose] public section
noncomputable section

open scoped ContDiff Manifold

namespace TruthMines.Core.Analysis.MatrixSmoothness

variable {𝕜 𝕂 E H X ι : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕂]
  [NormedAlgebra 𝕜 𝕂] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace X] [ChartedSpace H X] [Fintype ι] [DecidableEq ι]
  {n : ℕ∞ω} {M : X → Matrix ι ι 𝕂} {x : X}

omit [DecidableEq ι] in
private theorem contMDiffAt_entries
    (hM : ∀ i j, ContMDiffAt I 𝓘(𝕜,𝕂) n (fun y => M y i j) x) :
    ContMDiffAt I 𝓘(𝕜, ι → ι → 𝕂) n (fun y i j => M y i j) x :=
  contMDiffAt_pi_module_iff.mpr fun i =>
    contMDiffAt_pi_module_iff.mpr (hM i)

/-- The determinant preserves the differentiability of the matrix coordinate functions. -/
theorem contMDiffAt_det
    (hM : ∀ i j, ContMDiffAt I 𝓘(𝕜,𝕂) n (fun y => M y i j) x) :
    ContMDiffAt I 𝓘(𝕜,𝕂) n (fun y => (M y).det) x := by
  have hf : ContDiff 𝕜 n (fun A : ι → ι → 𝕂 => (show Matrix ι ι 𝕂 from A).det) :=
    contDiff_det (fun i j => contDiff_apply_apply 𝕜 i j)
  exact hf.comp_contMDiffAt (contMDiffAt_entries hM)

variable [CompleteSpace 𝕂]

/-- Smooth inverse entries at a point of a nonsingular matrix family,
by composing actual matrix inversion with the component map. -/
theorem contMDiffAt_inv_entry
    (hM : ∀ i j, ContMDiffAt I 𝓘(𝕜,𝕂) n (fun y => M y i j) x)
    (hdet : (M x).det ≠ 0) (i j : ι) :
    ContMDiffAt I 𝓘(𝕜,𝕂) n (fun y => (M y)⁻¹ i j) x := by
  have hf : ContDiffAt 𝕜 n (fun A : ι → ι → 𝕂 => (show Matrix ι ι 𝕂 from A)⁻¹ i j)
      (fun a b => M x a b) :=
    contDiffAt_inv_entry (fun a b => (contDiff_apply_apply 𝕜 a b).contDiffAt) hdet i j
  exact hf.comp_contMDiffAt (contMDiffAt_entries hM)

end TruthMines.Core.Analysis.MatrixSmoothness
end
