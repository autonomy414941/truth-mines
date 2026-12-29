module

public import TruthMines.Core.LinearAlgebra.PlaneRotations.Density
import Mathlib.Tactic.NormNum

/-!
# Density of rational special orthogonal matrices

The rational special orthogonal group embeds entrywise in the real one
with dense image in every dimension. A single exact rational rotation
in each coordinate plane already generates a dense subgroup of this
image; the proof is arithmetic, not a coefficient approximation that
could destroy orthogonality or determinant one.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TruthMines.Core.LinearAlgebra.PlaneRotations

abbrev RationalSO (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℚ

/-- The genuine entrywise rational-to-real group homomorphism. -/
def rationalSOToReal (n : ℕ) : RationalSO n →* SO n where
  toFun A := ⟨A.val.map (Rat.castHom ℝ), by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    obtain ⟨hO,hD⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp A.property
    constructor
    · have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ ↦ M.map (Rat.castHom ℝ))
        ((Matrix.mem_orthogonalGroup_iff (Fin n) ℚ).mp hO)
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
      exact h
    · change ((Rat.castHom ℝ).mapMatrix A.val).det = 1
      rw [← (Rat.castHom ℝ).map_det, hD, map_one]⟩
  map_one' := by
    apply Subtype.ext
    exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' A B := Subtype.ext Matrix.map_mul

theorem rationalSOToReal_injective (n : ℕ) : Function.Injective (rationalSOToReal n) := by
  intro A B h
  apply Subtype.ext
  ext i j
  apply Rat.cast_injective (α := ℝ)
  exact congrArg (fun M : SO n ↦ M.val i j) h

variable {n : ℕ}

/-- The exact Pythagorean rotation is already a rational determinant-one
orthogonal matrix; no projection back to the group is needed. -/
theorem circlePlane_pythagorean_mem_rationalRange (i j : Fin n) (h : i ≠ j) :
    circlePlaneHom i j h pythagoreanCircle ∈ (rationalSOToReal n).range := by
  let B : Matrix (Fin n) (Fin n) ℚ := planeRotation i j (3/5) (4/5)
  let A := circlePlaneHom i j h pythagoreanCircle
  have he : B.map (Rat.castHom ℝ) = A.val := by
    rw [planeRotation_map]
    change planeRotation i j ((Rat.castHom ℝ) (3/5)) ((Rat.castHom ℝ) (4/5)) =
      planeRotation i j (pythagoreanCircle : ℂ).re (pythagoreanCircle : ℂ).im
    norm_num [pythagoreanCircle_re, pythagoreanCircle_im]
  have hB : B ∈ Matrix.specialOrthogonalGroup (Fin n) ℚ :=
    planeRotation_mem_SO h (by norm_num)
  exact ⟨⟨B,hB⟩,Subtype.ext he⟩

/-- The group of rational points SO(n,Q) is dense in SO(n,R), including
the two degenerate small dimensions. -/
theorem denseRange_rationalSOToReal (n : ℕ) : DenseRange (rationalSOToReal n) := by
  have hle : generatedPlaneGroup (n := n) pythagoreanCircle ≤
      (rationalSOToReal n).range := by
    apply (Subgroup.closure_le _).mpr
    rintro A ⟨i,j,h,rfl⟩
    exact circlePlane_pythagorean_mem_rationalRange i j h.ne
  exact (dense_generatedPlaneGroup pythagoreanCircle pythagoreanCircle_pow_ne_one).mono hle

end TruthMines.Core.LinearAlgebra.PlaneRotations

end
