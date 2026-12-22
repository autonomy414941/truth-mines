module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Ring

/-!
# Axial gauge and the finite Hodge determinant

For a finite cochain differential, a volume-one frame separating gradients
and transverse coordinates gives a determinant comparison with the one-form
Hodge Laplacian. The root-incidence frame of a spanning tree is the
application to open lattice boxes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.LinearAlgebra.DiscreteHodge

open Matrix
open scoped Matrix

/-- In a volume-one edge frame split into gradients and transverse vectors,
the one-form Hodge determinant factors into its two Gram determinants. -/
theorem det_hodge_of_orthogonal_volumeFrame
    {a b v p 𝕂 : Type*} [CommRing 𝕂]
    [Fintype a] [Fintype b] [Fintype v] [Fintype p] [DecidableEq a] [DecidableEq b]
    (D₀ : Matrix (a ⊕ b) v 𝕂) (D₁ : Matrix p (a ⊕ b) 𝕂)
    (B : Matrix (a ⊕ b) a 𝕂) (X : Matrix (a ⊕ b) b 𝕂)
    (hgrad : D₁ * B = 0) (htrans : D₀.transpose * X = 0)
    (hvolume : (Matrix.fromCols B X).det ^ 2 = 1) :
    (D₀ * D₀.transpose + D₁.transpose * D₁).det =
      ((D₀.transpose * B).transpose * (D₀.transpose * B)).det *
        ((D₁ * X).transpose * (D₁ * X)).det := by
  let F := Matrix.fromCols B X
  let R : Matrix v a 𝕂 := D₀.transpose * B
  let S : Matrix p b 𝕂 := D₁ * X
  let H := D₀ * D₀.transpose + D₁.transpose * D₁
  have h₀ : D₀.transpose * F = Matrix.fromCols R (0 : Matrix v b 𝕂) := by
    ext i j
    cases j with
    | inl j => rfl
    | inr j =>
      change (D₀.transpose * X) i j = 0
      rw [htrans]
      rfl
  have h₁ : D₁ * F = Matrix.fromCols (0 : Matrix p a 𝕂) S := by
    ext i j
    cases j with
    | inl j =>
      change (D₁ * B) i j = 0
      rw [hgrad]
      rfl
    | inr j => rfl
  have hgram₀ : (Matrix.fromCols R (0 : Matrix v b 𝕂)).transpose *
        Matrix.fromCols R (0 : Matrix v b 𝕂) =
      Matrix.fromBlocks (R.transpose * R) 0 0 (0 : Matrix b b 𝕂) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply]
  have hgram₁ : (Matrix.fromCols (0 : Matrix p a 𝕂) S).transpose *
        Matrix.fromCols (0 : Matrix p a 𝕂) S =
      Matrix.fromBlocks (0 : Matrix a a 𝕂) 0 0 (S.transpose * S) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply]
  have hsum : F.transpose * H * F =
      (D₀.transpose * F).transpose * (D₀.transpose * F) +
        (D₁ * F).transpose * (D₁ * F) := by
    simp only [H, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hframe : F.transpose * H * F =
      Matrix.fromBlocks (R.transpose * R) 0 0 (S.transpose * S) := by
    rw [hsum, h₀, h₁, hgram₀, hgram₁]
    ext i j
    cases i <;> cases j <;> simp
  have hd := congrArg Matrix.det hframe
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_fromBlocks_zero₂₁] at hd
  change H.det = (R.transpose * R).det * (S.transpose * S).det
  calc
    H.det = F.det ^ 2 * H.det := by rw [show F.det ^ 2 = 1 from hvolume, one_mul]
    _ = F.det * H.det * F.det := by ring
    _ = _ := hd


/-- The axial determinant factorization in a volume-one frame.
Here `B` consists of rooted gradients, `J` gives full gradients from them,
and `Z` inserts axial coordinates. Orthogonalization of `Z` does not
change either the frame volume or its curl. -/
theorem det_hodge_axial_factorization
    {a b v p 𝕂 : Type*} [Field 𝕂]
    [Fintype a] [Fintype b] [Fintype v] [Fintype p] [DecidableEq a] [DecidableEq b]
    (D₁ : Matrix p (a ⊕ b) 𝕂)
    (B : Matrix (a ⊕ b) a 𝕂) (J : Matrix a v 𝕂) (Z : Matrix (a ⊕ b) b 𝕂)
    (hgrad : D₁ * B = 0) (hB : IsUnit (B.transpose * B).det)
    (hvolume : (Matrix.fromCols B Z).det ^ 2 = 1) :
    ((B * J) * (B * J).transpose + D₁.transpose * D₁).det =
      (B.transpose * B).det ^ 2 * (J * J.transpose).det *
        ((D₁ * Z).transpose * (D₁ * Z)).det := by
  let G := B.transpose * B
  let U := G⁻¹ * (B.transpose * Z)
  let X := Z - B * U
  have hGU : G * U = B.transpose * Z := Matrix.mul_nonsing_inv_cancel_left G (B.transpose * Z) hB
  have hBX : B.transpose * X = 0 := by
    change B.transpose * (Z - B * U) = 0
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, show B.transpose * B = G from rfl, hGU, sub_self]
  have htrans : (B * J).transpose * X = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, hBX, Matrix.mul_zero]
  have hcurl : D₁ * X = D₁ * Z := by
    change D₁ * (Z - B * U) = D₁ * Z
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hgrad, Matrix.zero_mul, sub_zero]
  have hframe : Matrix.fromCols B X =
      Matrix.fromCols B Z * Matrix.fromBlocks (1 : Matrix a a 𝕂) (-U) 0
        (1 : Matrix b b 𝕂) := by
    rw [Matrix.fromCols_mul_fromBlocks]
    simp [X, sub_eq_add_neg, add_comm]
  have hvolumeX : (Matrix.fromCols B X).det ^ 2 = 1 := by
    rw [hframe, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁]
    simpa only [Matrix.det_one, mul_one] using hvolume
  have hgradB : (B * J).transpose * B = J.transpose * G := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, G]
  have hgrad_det :
      (((B * J).transpose * B).transpose * ((B * J).transpose * B)).det =
        G.det ^ 2 * (J * J.transpose).det := by
    calc
      _ = ((J.transpose * G).transpose * (J.transpose * G)).det :=
        congrArg (fun M : Matrix v a 𝕂 => (M.transpose * M).det) hgradB
      _ = ((G.transpose * J) * (J.transpose * G)).det := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (G.transpose * (J * J.transpose) * G).det := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        ring
  rw [det_hodge_of_orthogonal_volumeFrame _ D₁ B X hgrad htrans hvolumeX,
    hgrad_det, hcurl]

/-- Rooted incidence drops the root column. Adding it back as minus the
sum of the retained columns gives one rank-one Gram correction. -/
def rootedGradientColumns {a 𝕂 : Type*} [Ring 𝕂] [DecidableEq a] :
    Matrix a (a ⊕ Unit) 𝕂 :=
  Matrix.fromCols 1 (Matrix.replicateCol Unit fun _ => -1)

theorem rootedGradientColumns_gram_det {a 𝕂 : Type*} [Fintype a]
    [DecidableEq a] [CommRing 𝕂] :
    ((rootedGradientColumns : Matrix a (a ⊕ Unit) 𝕂) *
      rootedGradientColumns.transpose).det = (Fintype.card a : 𝕂) + 1 := by
  unfold rootedGradientColumns
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.transpose_replicateCol,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]


/-- The factor from the single constant scalar mode, expressed before taking
the zero-shift limit. Sylvester's identity compares the full scalar
Laplacian with its rooted-coordinate correction. -/
theorem det_shifted_rooted_scalar {a 𝕂 : Type*} [Fintype a] [DecidableEq a] [Field 𝕂]
    (G : Matrix a a 𝕂) {t : 𝕂} (ht : t ≠ 0) :
    let J : Matrix a (a ⊕ Unit) 𝕂 := rootedGradientColumns
    (t • 1 + J.transpose * G * J).det = t * (t • 1 + J * J.transpose * G).det := by
  let J : Matrix a (a ⊕ Unit) 𝕂 := rootedGradientColumns
  change (t • 1 + J.transpose * G * J).det = t * (t • 1 + J * J.transpose * G).det
  have hSyl : (1 + t⁻¹ • (J.transpose * G * J)).det = (1 + t⁻¹ • (J * J.transpose * G)).det := by
    simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] using
      (Matrix.det_one_add_mul_comm (t⁻¹ • (J.transpose * G)) J)
  have hL : t • 1 + J.transpose * G * J = t • (1 + t⁻¹ • (J.transpose * G * J)) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
  have hR : t • 1 + J * J.transpose * G = t • (1 + t⁻¹ • (J * J.transpose * G)) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
  rw [hL, hR, Matrix.det_smul, Matrix.det_smul, hSyl]
  simp [Fintype.card_sum, pow_succ, mul_comm, mul_assoc]

end TruthMines.Core.LinearAlgebra.DiscreteHodge
