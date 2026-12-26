module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.Statement
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Strict separation of the fourth coefficient for a sum of normal matrices. -/

@[expose] public section

open Matrix Finset BigOperators

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient

private noncomputable def basis : Matrix (Fin 5) (Fin 5) ℂ := fun i j => (vZ i j : ℂ) / 7
private def spectrum (x : Fin 5 → G) (i : Fin 5) : ℂ := 49 * (x i : ℂ)

private lemma basis_unitary : basis ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis, vZ, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_succ, Matrix.of_apply]

private lemma matrix_identity : Matrix.diagonal (spectrum aZ) +
    basis * Matrix.diagonal (spectrum bZ) * star basis = sumZ.map GaussianInt.toComplex := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spectrum, basis, aZ, bZ, vZ, sumZ, gi, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Matrix.map_apply, Matrix.of_apply, GaussianInt.toComplex_def'] <;> ring

private lemma fourth_formula (x : Fin 5 → ℂ) :
    fourth x = fourthPoly (x 0) (x 1) (x 2) (x 3) (x 4) := by
  have h0 : (univ : Finset (Fin 5)).erase 0 = {1,2,3,4} := by decide
  have h1 : (univ : Finset (Fin 5)).erase 1 = {0,2,3,4} := by decide
  have h2 : (univ : Finset (Fin 5)).erase 2 = {0,1,3,4} := by decide
  have h3 : (univ : Finset (Fin 5)).erase 3 = {0,1,2,4} := by decide
  have h4 : (univ : Finset (Fin 5)).erase 4 = {0,1,2,3} := by decide
  rw [fourth, Fin.sum_univ_five, h0, h1, h2, h3, h4]
  norm_num [fourthPoly, Finset.prod_insert]; ring

private def phase : G := gi (-19) 15

private def proj : ℂ →ₗ[ℝ] ℝ where
  toFun z := ((phase : ℂ) * z).re
  map_add' z w := by simp [mul_add]
  map_smul' r z := by simp; ring

private lemma proj_cast (z : G) : proj (z : ℂ) = ((phase*z).re : ℝ) := by
  change ((phase : ℂ) * (z : ℂ)).re = _
  rw [← GaussianInt.toComplex_mul, ← GaussianInt.intCast_re]

private def atom (σ : Equiv.Perm (Fin 5)) : G :=
  fourthPoly (aZ 0+bZ (σ 0)) (aZ 1+bZ (σ 1)) (aZ 2+bZ (σ 2))
    (aZ 3+bZ (σ 3)) (aZ 4+bZ (σ 4))

private lemma vertex_identity (σ : Equiv.Perm (Fin 5)) :
    fourth (fun i => spectrum aZ i + spectrum bZ (σ i)) =
    ((49 : ℝ)^4) • (atom σ : ℂ) := by
  rw [fourth_formula]
  simp only [spectrum, atom, fourthPoly, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
  ring

private lemma vertex_bound (σ : Equiv.Perm (Fin 5)) :
    proj (fourth (fun i => spectrum aZ i + spectrum bZ (σ i))) ≤
    (49 : ℝ)^4 * (-309144007) := by
  rw [vertex_identity, map_smul, smul_eq_mul, proj_cast]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast gain_perm σ

/-- Merikoski and Virtanen's single-coefficient conjecture (E₄) is false.
The counterexample has order five; the original determinant conjecture is
not the statement negated here. -/
theorem not_fourthCoefficientConjectureFive : ¬ FourthCoefficientConjectureFive := by
  intro h
  have hmem := h (spectrum aZ) (spectrum bZ) ⟨basis, basis_unitary⟩
  have inclusion : Set.range (fun σ : Equiv.Perm (Fin 5) =>
      fourth (fun i => spectrum aZ i + spectrum bZ (σ i))) ⊆
      {z : ℂ | proj z ≤ (49 : ℝ)^4 * (-309144007)} := by
    rintro _ ⟨σ, rfl⟩
    exact vertex_bound σ
  have hle := convexHull_min inclusion (convex_halfSpace_le proj.isLinear _) hmem
  change proj ((Matrix.diagonal (spectrum aZ) +
    basis * Matrix.diagonal (spectrum bZ) * star basis).charpoly.coeff 1) ≤ _ at hle
  rw [matrix_identity, Matrix.charpoly_map, Polynomial.coeff_map, sumZ_coeff] at hle
  change proj (gi 19380402923833 94160008385212 : ℂ) ≤ _ at hle
  rw [proj_cast] at hle
  have val : (phase * gi 19380402923833 94160008385212).re = -1780627781331007 := by decide
  rw [val] at hle
  norm_num at hle

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient
