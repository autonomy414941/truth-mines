module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem square_psd {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : (M * M).PosSemidef := by
  simpa only [hM.eq] using Matrix.posSemidef_conjTranspose_mul_self M

omit [DecidableEq ι] in
/-- Domination by a positive operator forces vanishing on its kernel. -/
private theorem kernel_of_psd_domination {A B : Matrix ι ι ℂ} {c : ℝ}
    (hB : B.PosSemidef) (h : (c • A - B).PosSemidef) {x : ι → ℂ}
    (hx : A *ᵥ x = 0) : B *ᵥ x = 0 := by
  have hc := h.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hx, smul_zero, zero_sub, dotProduct_neg] at hc
  exact hB.dotProduct_mulVec_zero_iff.mp
    (le_antisymm (neg_nonneg.mp hc) (hB.dotProduct_mulVec_nonneg x))

private theorem domination_fixes_support {A B Q : Matrix ι ι ℂ} {c : ℝ}
    (hB : B.PosSemidef) (hQ : Q.IsHermitian) (hAQ : A * Q = A)
    (hDom : (c • A - B).PosSemidef) :
    B * Q = B ∧ Q * B = B := by
  have hA : A * (1 - Q) = 0 := by rw [mul_sub, mul_one, hAQ, sub_self]
  have hZ : B * (1 - Q) = 0 := by
    ext i j
    let x := (1 - Q).col j
    have hx : A *ᵥ x = 0 := by
      ext k
      change (A * (1 - Q)) k j = 0
      rw [hA, Matrix.zero_apply]
    exact congrFun (kernel_of_psd_domination hB hDom hx) i
  rw [mul_sub, mul_one, sub_eq_zero] at hZ
  refine ⟨hZ.symm, ?_⟩
  have h := congrArg Matrix.conjTranspose hZ.symm
  simpa only [conjTranspose_mul, hQ.eq, hB.isHermitian.eq] using h

/-- The quadratic operator inequality is exactly the lower bound on
all positive eigenvalues of a positive-semidefinite Hamiltonian. -/
theorem gap_iff_positive_eigenvalues (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (ε : ℝ) :
    (A * A - ε • A).PosSemidef ↔
      ∀ i, 0 < hA.isHermitian.eigenvalues i → ε ≤ hA.isHermitian.eigenvalues i := by
  let η := hA.isHermitian.eigenvalues
  let E : Matrix ι ι ℂ := Matrix.diagonal fun i => (η i : ℂ)
  let U : Matrix ι ι ℂ := ↑hA.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have hAe : A = U * E * Uᴴ := hA.isHermitian.spectral_theorem
  have hAA : A * A = U * (E * E) * Uᴴ := by
    rw [hAe]
    calc
      _ = U * E * (Uᴴ * U) * E * Uᴴ := by noncomm_ring
      _ = _ := by rw [hU, mul_one, mul_assoc U E E]
  have hp : A * A - ε • A = U * (E * E - ε • E) * Uᴴ := by
    calc
      _ = U * (E * E) * Uᴴ - ε • (U * E * Uᴴ) := congrArg₂ Sub.sub hAA (congrArg (ε • ·) hAe)
      _ = _ := by rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hdiag : E * E - ε • E =
      Matrix.diagonal (fun i => (((η i - ε) * η i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [E, Matrix.diagonal_mul_diagonal, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, sub_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.real_smul]
    · simp [E, Matrix.diagonal_mul_diagonal, hij]
  rw [hp]
  change (U * (E * E - ε • E) * star U).PosSemidef ↔ _
  have hUnit : IsUnit U := Unitary.isUnit_coe
  rw [hUnit.posSemidef_star_right_conjugate_iff, hdiag, Matrix.posSemidef_diagonal_iff]
  constructor
  · intro h i hi
    have hh : 0 ≤ (η i - ε) * η i := by exact_mod_cast h i
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hi)
  · intro h i
    have hi : 0 ≤ η i := hA.eigenvalues_nonneg i
    have hh : 0 ≤ (η i - ε) * η i := by
      rcases hi.eq_or_lt with hz | hpos
      · simp only [← hz, mul_zero, le_refl]
      · exact mul_nonneg (sub_nonneg.mpr (h i hpos)) hi
    exact_mod_cast hh

/-- For the positive spectral support projection `Q` of `A`, the certified
operator comparison is `ε • Q ≤ A`, including when `ε = 0`. -/
theorem exists_dominated_support_projection (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (ε : ℝ) (hGap : (A * A - ε • A).PosSemidef) :
    ∃ Q : Matrix ι ι ℂ, Q.IsHermitian ∧ Q * Q = Q ∧ A * Q = A ∧
      (A - ε • Q).PosSemidef := by
  let η := hA.isHermitian.eigenvalues
  let E : Matrix ι ι ℂ := Matrix.diagonal fun i => (η i : ℂ)
  let J : Matrix ι ι ℂ := Matrix.diagonal fun i => if η i = 0 then 0 else 1
  let U : Matrix ι ι ℂ := ↑hA.isHermitian.eigenvectorUnitary
  have hU₁ : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have hAe : A = U * E * Uᴴ := hA.isHermitian.spectral_theorem
  have hη (i : ι) (hne : η i ≠ 0) : ε ≤ η i :=
    (gap_iff_positive_eigenvalues A hA ε).mp hGap i
      (lt_of_le_of_ne (hA.eigenvalues_nonneg i) hne.symm)
  have hEJ : E * J = E := by
    simp only [E, J, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : η i = 0 <;> simp [h]
  have hJJ : J * J = J := by
    simp only [J, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : η i = 0 <;> simp [h]
  have hJh : Jᴴ = J := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases h : η i = 0 <;> simp [J, h]
    · simp [J, hij, Ne.symm hij]
  have hEsub : (E - ε • J).PosSemidef := by
    have he : E - ε • J =
        Matrix.diagonal (fun i => ((η i - ε * (if η i = 0 then 0 else 1) : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases h : η i = 0 <;> simp [E, J, h, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      · simp [E, J, Matrix.sub_apply, Matrix.smul_apply, hij]
    rw [he, Matrix.posSemidef_diagonal_iff]
    intro i
    have hh : 0 ≤ η i - ε * (if η i = 0 then 0 else 1) := by
      by_cases hi : η i = 0
      · simp [hi]
      · simpa [hi] using sub_nonneg.mpr (hη i hi)
    exact_mod_cast hh
  let Q := U * J * Uᴴ
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · change (U * J * Uᴴ)ᴴ = U * J * Uᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hJh, mul_assoc]
  · calc
      _ = U * J * (Uᴴ * U) * J * Uᴴ := by dsimp only [Q]; noncomm_ring
      _ = _ := by rw [hU₁, mul_one, mul_assoc U J J, hJJ]
  · calc
      _ = U * E * (Uᴴ * U) * J * Uᴴ := by rw [hAe]; dsimp only [Q]; noncomm_ring
      _ = _ := by rw [hU₁, mul_one, mul_assoc U E J, hEJ]; exact hAe.symm
  · have he : A - ε • Q = U * (E - ε • J) * Uᴴ := by
      rw [hAe, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [he]
    exact hEsub.mul_mul_conjTranspose_same U

/-- A single shifted operator square gives the local lower comparison. -/
theorem deformed_square_lower {A B : Matrix ι ι ℂ} {ε L S M : ℝ}
    (hε : 0 ≤ ε) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hGap : (A * A - ε • A).PosSemidef) (hDom : (M • A - B).PosSemidef) :
    (L ^ 2 • (B * B) - (2 * L * ε * S) • B + (ε * S ^ 2) • A).PosSemidef := by
  obtain ⟨Q, hQh, hQid, hAQ, hQbound⟩ := exists_dominated_support_projection A hA ε hGap
  obtain ⟨hBQ, hQB⟩ := domination_fixes_support hB hQh hAQ hDom
  let X : Matrix ι ι ℂ := L • B - (ε * S) • Q
  have hX : X.IsHermitian := by
    change (L • B - (ε * S) • Q)ᴴ = L • B - (ε * S) • Q
    simp only [conjTranspose_sub, conjTranspose_smul, star_trivial, hB.isHermitian.eq, hQh.eq]
  have h := (square_psd hX).add (hQbound.smul (mul_nonneg hε (sq_nonneg S)))
  have he : X * X + (ε * S ^ 2) • (A - ε • Q) =
      L ^ 2 • (B * B) - (2 * L * ε * S) • B + (ε * S ^ 2) • A := by
    simp only [X, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hBQ, hQB, hQid, smul_sub]
    module
  rwa [he] at h

/-- Sum the local shifted-square inequalities using the two exact window sums. -/
theorem sum_deformed_squares_lower {κ : Type*} [Fintype κ]
    (A B : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) (ε L S M : ℝ)
    (hε : 0 ≤ ε) (hA : ∀ k, (A k).PosSemidef) (hB : ∀ k, (B k).PosSemidef)
    (hGap : ∀ k, (A k * A k - ε • A k).PosSemidef)
    (hDom : ∀ k, (M • A k - B k).PosSemidef)
    (hSumA : ∑ k, A k = L • H) (hSumB : ∑ k, B k = S • H) :
    (L ^ 2 • (∑ k, B k * B k) - (L * ε * S ^ 2) • H).PosSemidef := by
  have h := Matrix.posSemidef_sum
    (x := fun k => L ^ 2 • (B k * B k) - (2 * L * ε * S) • B k + (ε * S ^ 2) • A k)
    Finset.univ (fun k _ => deformed_square_lower hε (hA k) (hB k) (hGap k) (hDom k))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    hSumA, hSumB, smul_smul] at h
  convert h using 1
  module

end TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov
