module

public import TruthMines.Results.OptimalMatrixOrbitDimension.Statement
public import Mathlib.Tactic

/-! # Genuine orthogonal and unitary orbits of rank-one matrix representatives -/

@[expose] public section

open WithLp
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {r n : ℕ}

abbrev RowSpace (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := EuclideanSpace 𝕜 (Fin n)

/-- Pad a single row by exact zero rows, to any rectangle with at least one row. -/
def singleRow (i : Fin r) (x : RowSpace 𝕜 n) : Rect 𝕜 r n :=
  fun k j => if k = i then x j else 0

theorem rowFrobenius_sq (A : Rect 𝕜 r n) :
    ‖A‖^2 = ∑ i, ‖toLp 2 (A i)‖^2 := by
  change ‖toLp 2 (fun i => toLp 2 (A i))‖^2 = _
  exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin r => RowSpace 𝕜 n) _

theorem singleRow_norm (i : Fin r) (x : RowSpace 𝕜 n) : ‖singleRow i x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rowFrobenius_sq]
  have hr (k : Fin r) : toLp 2 ((singleRow i x) k) = if k=i then x else 0 := by
    ext j; by_cases h : k=i <;> simp [singleRow,h]
  simp_rw [hr,apply_ite norm, norm_zero,ite_pow, zero_pow (by decide : 2 ≠ 0)]
  simp

theorem mul_singleRow_apply (U : Matrix (Fin r) (Fin r) 𝕜) (i : Fin r)
    (x : RowSpace 𝕜 n) (k : Fin r) (j : Fin n) :
    (U * singleRow i x) k j = U k i * x j := by
  simp [Matrix.mul_apply, singleRow, mul_ite]

theorem orbitDistance_le_norm (X Y : Rect 𝕜 r n) : orbitDistance X Y ≤ ‖X-Y‖ := by
  have hb : BddBelow (Set.range (fun U : Matrix.unitaryGroup (Fin r) 𝕜 =>
      ‖X-(U : Matrix (Fin r) (Fin r) 𝕜)*Y‖)) := ⟨0, by rintro _ ⟨U,rfl⟩; positivity⟩
  simpa [orbitDistance] using ciInf_le hb (1 : Matrix.unitaryGroup (Fin r) 𝕜)

theorem orbitDistance_singleRow_le (i : Fin r) (x y : RowSpace 𝕜 n) :
    orbitDistance (singleRow i x) (singleRow i y) ≤ ‖x-y‖ := by
  have he : singleRow i x - singleRow i y = singleRow i (x-y) := by
    ext k j; by_cases h : k=i <;> simp [singleRow,h]
  exact (orbitDistance_le_norm _ _).trans (by rw [he,singleRow_norm])

theorem unitary_column_sq (U : Matrix.unitaryGroup (Fin r) 𝕜) (i : Fin r) :
    ∑ k, ‖(U : Matrix (Fin r) (Fin r) 𝕜) k i‖^2 = 1 := by
  have h : (U : Matrix (Fin r) (Fin r) 𝕜)ᴴ * U = 1 := Unitary.star_mul_self_of_mem U.2
  have hd := congrArg (fun A : Matrix (Fin r) (Fin r) 𝕜 => RCLike.re (A i i)) h
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq, RCLike.one_re,
    map_sum,← starRingEnd_apply,RCLike.conj_mul] at hd
  simpa using hd

/-- For orthogonal row directions no choice of mixing the padded rows can
decrease their Hilbert–Schmidt separation. -/
theorem singleRow_orthogonal_norm_sq (i : Fin r) (x y : RowSpace 𝕜 n)
    (hxy : ⟪x,y⟫_𝕜 = 0) (U : Matrix.unitaryGroup (Fin r) 𝕜) :
    ‖singleRow i x-(U : Matrix (Fin r) (Fin r) 𝕜)*singleRow i y‖^2 = ‖x‖^2+‖y‖^2 := by
  let M : Matrix (Fin r) (Fin r) 𝕜 := U
  have hrow (k : Fin r) : toLp 2 ((singleRow i x-M*singleRow i y) k) =
      (if k=i then x else 0) - M k i • y := by
    ext j; by_cases h : k=i <;> simp [singleRow,mul_singleRow_apply, h]
  have hs (k : Fin r) : ‖(if k=i then x else 0)- M k i • y‖^2 =
      (if k=i then ‖x‖^2 else 0) + ‖M k i‖^2*‖y‖^2 := by
    by_cases hk : k=i
    · simp [hk,norm_sub_sq (𝕜 := 𝕜), inner_smul_right, hxy, norm_smul, mul_pow]
    · simp [hk,norm_smul,mul_pow]
  change ‖singleRow i x-M*singleRow i y‖^2 = _
  rw [rowFrobenius_sq]
  simp_rw [hrow,hs,Finset.sum_add_distrib,← Finset.sum_mul]
  simp [M, unitary_column_sq]

theorem orbitDistance_singleRow_orthogonal (i : Fin r) (x y : RowSpace 𝕜 n)
    (hxy : ⟪x,y⟫_𝕜 = 0) :
    orbitDistance (singleRow i x) (singleRow i y) = Real.sqrt (‖x‖^2+‖y‖^2) := by
  have h (U : Matrix.unitaryGroup (Fin r) 𝕜) :
      ‖singleRow i x-(U : Matrix (Fin r) (Fin r) 𝕜)*singleRow i y‖ =
      Real.sqrt (‖x‖^2+‖y‖^2) := by
    rw [← singleRow_orthogonal_norm_sq i x y hxy U, Real.sqrt_sq (norm_nonneg _)]
  simp [orbitDistance,h]

end TruthMines.Results.OptimalMatrixOrbitDimension
