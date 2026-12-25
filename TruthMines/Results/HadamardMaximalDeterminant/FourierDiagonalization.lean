module

public import TruthMines.Results.HadamardMaximalDeterminant.Defs
public import TruthMines.Results.HadamardMaximalDeterminant.PafObstructions
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Fourier–Wiener–Khinchin Spectral Formula for Bordered Bicirculant Determinants

Proves the exact integer Gram reduction and Wiener–Khinchin cosine-product formula for
`borderedBicirculant a b` of odd order `1 + (2 * h + 1) + (2 * h + 1) = 4 * h + 3`:
- `circulant_mul_comm`, `circulant_transpose_mul_self`: integer circulant algebra and
  `Aᵀ * A = circulant (paf a)`.
- `sumDiff_gram_borderedBicirculant`: sum-difference block diagonalization of `Xᵀ * X` over `ℤ`
  into `circulant (pafSum a b)` and `circulant (pafSum a b) + 2 • allOnes`.
- `sq_det_borderedBicirculant_complex`: exact DFT block-diagonalization over `ℂ`.
- `abs_det_borderedBicirculant_odd`: Wiener–Khinchin real cosine-product identity
  `|((borderedBicirculant a b).det : ℝ)| =`
  `|(seqSum a)^2 + (seqSum b)^2 + 2 * (2 * h + 1) * seqSum b| * ∏ u : Fin h, wienerEigenvalue a b u.succ ^ 2`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Integer Circulant Algebra and Sum-Difference Gram Reduction -/

theorem circulant_mul_comm {m : ℕ} [NeZero m] (a b : Fin m → ℤ) :
    circulant a * circulant b = circulant b * circulant a := by
  ext i k
  simp only [Matrix.mul_apply, circulant, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (i + k)) _ _ fun r => ?_
  change a (r - i) * b (k - r) = b (i + k - r - i) * a (k - (i + k - r))
  have h1 : i + k - r - i = k - r := by abel
  have h2 : k - (i + k - r) = r - i := by abel
  rw [h1, h2, mul_comm]

theorem circulant_transpose {m : ℕ} [NeZero m] (a : Fin m → ℤ) :
    (circulant a)ᵀ = circulant (fun i => a (-i)) := by
  ext i j
  simp only [Matrix.transpose_apply, circulant, Matrix.of_apply]
  rw [neg_sub]

theorem circulant_transpose_mul_comm {m : ℕ} [NeZero m] (a b : Fin m → ℤ) :
    (circulant a)ᵀ * circulant b = circulant b * (circulant a)ᵀ := by
  rw [circulant_transpose]
  exact circulant_mul_comm _ b

theorem circulant_mul_transpose_self {m : ℕ} [NeZero m] (a : Fin m → ℤ) :
    circulant a * (circulant a)ᵀ = (circulant a)ᵀ * circulant a := by
  rw [circulant_transpose]
  exact circulant_mul_comm a _

theorem circulant_transpose_mul_self {m : ℕ} [NeZero m] (a : Fin m → ℤ) :
    (circulant a)ᵀ * circulant a = circulant (paf a) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, circulant, Matrix.of_apply]
  unfold paf
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => ?_
  change a (i - j) * a (k - j) = a (i - j) * a (i - j + (k - i))
  have h : i - j + (k - i) = k - j := by abel
  rw [h]

theorem sum_row_circulant {m : ℕ} [NeZero m] (a : Fin m → ℤ) (i : Fin m) :
    ∑ j : Fin m, circulant a i j = seqSum a := by
  unfold circulant seqSum
  simp only [Matrix.of_apply]
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ => rfl

theorem sum_col_circulant {m : ℕ} [NeZero m] (a : Fin m → ℤ) (j : Fin m) :
    ∑ i : Fin m, circulant a i j = seqSum a := by
  unfold circulant seqSum
  simp only [Matrix.of_apply]
  exact Fintype.sum_equiv (Equiv.subLeft j) _ _ fun _ => rfl

/-- Reduced Gram matrix `(borderedBicirculantSum a b)ᵀ * borderedBicirculantSum a b`. -/
def gramBordered {m : ℕ} (a b : Fin m → ℤ) :
    Matrix (Unit ⊕ Fin m ⊕ Fin m) (Unit ⊕ Fin m ⊕ Fin m) ℤ :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl (), Sum.inl () => 2 * (m : ℤ) + 1
    | Sum.inl (), Sum.inr (Sum.inl _) => 1 + seqSum a - seqSum b
    | Sum.inl (), Sum.inr (Sum.inr _) => seqSum a + seqSum b - 1
    | Sum.inr (Sum.inl _), Sum.inl () => 1 + seqSum a - seqSum b
    | Sum.inr (Sum.inr _), Sum.inl () => seqSum a + seqSum b - 1
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => pafSum a b (j - i) + 1
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => -1
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => pafSum a b (j - i) + 1

theorem transpose_mul_borderedBicirculantSum {m : ℕ} [NeZero m] (a b : Fin m → ℤ) :
    (borderedBicirculantSum a b)ᵀ * borderedBicirculantSum a b = gramBordered a b := by
  have hATA := circulant_transpose_mul_self a
  have hBTB := circulant_transpose_mul_self b
  have hAAT : circulant a * (circulant a)ᵀ = circulant (paf a) :=
    (circulant_mul_transpose_self a).trans hATA
  have hBBT : circulant b * (circulant b)ᵀ = circulant (paf b) :=
    (circulant_mul_transpose_self b).trans hBTB
  have hATB := circulant_transpose_mul_comm a b
  have hBTA := circulant_transpose_mul_comm b a
  ext r c
  rcases r with ⟨⟩ | (i | i) <;> rcases c with ⟨⟩ | (j | j)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, borderedBicirculantSum, gramBordered]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      borderedBicirculantSum, Matrix.of_apply, gramBordered, one_mul, neg_mul,
      Finset.sum_neg_distrib]
    rw [sum_col_circulant a j, sum_row_circulant b j]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      borderedBicirculantSum, Matrix.of_apply, gramBordered, one_mul, neg_mul, mul_neg, neg_neg]
    rw [sum_col_circulant b j, sum_row_circulant a j]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      borderedBicirculantSum, Matrix.of_apply, gramBordered, mul_one, mul_neg,
      Finset.sum_neg_distrib]
    rw [sum_col_circulant a i, sum_row_circulant b i]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      borderedBicirculantSum, Matrix.of_apply, gramBordered, one_mul]
    have h1 : (∑ x : Fin m, circulant a x i * circulant a x j) = paf a (j - i) := by
      simpa [Matrix.mul_apply, circulant] using congr_fun (congr_fun hATA i) j
    have h2 : (∑ x : Fin m, circulant b i x * circulant b j x) = paf b (j - i) := by
      simpa [Matrix.mul_apply, circulant] using congr_fun (congr_fun hBBT i) j
    rw [h1, h2]
    unfold pafSum
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      borderedBicirculantSum, Matrix.of_apply, gramBordered, one_mul, mul_neg,
      Finset.sum_neg_distrib]
    have h1 : (∑ x : Fin m, circulant a x i * circulant b x j) =
        ∑ x : Fin m, circulant b i x * circulant a j x := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hATB i) j
    linarith
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      borderedBicirculantSum, Matrix.of_apply, gramBordered, mul_one, mul_neg, neg_neg]
    rw [sum_col_circulant b i, sum_row_circulant a i]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      borderedBicirculantSum, Matrix.of_apply, gramBordered, neg_mul, one_mul,
      Finset.sum_neg_distrib]
    have h1 : (∑ x : Fin m, circulant b x i * circulant a x j) =
        ∑ x : Fin m, circulant a i x * circulant b j x := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hBTA i) j
    linarith
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      borderedBicirculantSum, Matrix.of_apply, gramBordered, neg_mul, mul_neg, neg_neg, one_mul]
    have h1 : (∑ x : Fin m, circulant b x i * circulant b x j) = paf b (j - i) := by
      simpa [Matrix.mul_apply, circulant] using congr_fun (congr_fun hBTB i) j
    have h2 : (∑ x : Fin m, circulant a i x * circulant a j x) = paf a (j - i) := by
      simpa [Matrix.mul_apply, circulant] using congr_fun (congr_fun hAAT i) j
    rw [h1, h2]
    unfold pafSum
    ring

/-! ## Section 2: Sum-Difference and Unitary DFT Block Diagonalization over `ℂ` -/

/-- Integer sum-difference basis `P = [[1, 0, 0], [0, I, I], [0, I, -I]]`. -/
def sumDiffBasis (m : ℕ) :
    Matrix (Unit ⊕ Fin m ⊕ Fin m) (Unit ⊕ Fin m ⊕ Fin m) ℤ :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl (), Sum.inl () => 1
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i = j then 1 else 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => if i = j then 1 else 0
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inl j) => if i = j then 1 else 0
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => if i = j then -1 else 0
    | _, _ => 0

def sumDiffDiag (m : ℕ) : Unit ⊕ Fin m ⊕ Fin m → ℤ
  | Sum.inl () => 1
  | Sum.inr _ => 2

theorem transpose_mul_sumDiffBasis (m : ℕ) :
    (sumDiffBasis m)ᵀ * sumDiffBasis m = Matrix.diagonal (sumDiffDiag m) := by
  ext r c
  rcases r with ⟨⟩ | (i | i) <;> rcases c with ⟨⟩ | (j | j)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal]
  · by_cases hij : i = j
    · subst hij
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal]
    · have hji : j ≠ i := Ne.symm hij
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal,
        hij, hji]
  · by_cases hij : i = j
    · subst hij
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal]
    · have hji : j ≠ i := Ne.symm hij
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal, hji]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal]
  · by_cases hij : i = j
    · subst hij
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal]
    · have hji : j ≠ i := Ne.symm hij
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal, hji]
  · by_cases hij : i = j
    · subst hij
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal]
    · have hji : j ≠ i := Ne.symm hij
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, sumDiffDiag, Matrix.diagonal,
        hij, hji]

theorem det_sq_sumDiffBasis (m : ℕ) :
    (sumDiffBasis m).det ^ 2 = (2 : ℤ) ^ (m + m) := by
  have h := congr_arg Matrix.det (transpose_mul_sumDiffBasis m)
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_diagonal] at h
  rw [h]
  simp [Fintype.prod_sum_type, sumDiffDiag, Finset.prod_const, Fintype.card_fin, pow_add]

/-- Decoupled integer Gram matrix `(sumDiffBasis m)ᵀ * gramBordered a b * sumDiffBasis m`. -/
def decoupledGram {m : ℕ} (a b : Fin m → ℤ) :
    Matrix (Unit ⊕ Fin m ⊕ Fin m) (Unit ⊕ Fin m ⊕ Fin m) ℤ :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl (), Sum.inl () => 2 * (m : ℤ) + 1
    | Sum.inl (), Sum.inr (Sum.inl _) => 2 * seqSum a
    | Sum.inl (), Sum.inr (Sum.inr _) => 2 * (1 - seqSum b)
    | Sum.inr (Sum.inl _), Sum.inl () => 2 * seqSum a
    | Sum.inr (Sum.inr _), Sum.inl () => 2 * (1 - seqSum b)
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => 2 * pafSum a b (j - i)
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => 2 * pafSum a b (j - i) + 4

theorem sumDiff_mul_gramBordered {m : ℕ} (a b : Fin m → ℤ) :
    (sumDiffBasis m)ᵀ * gramBordered a b * sumDiffBasis m = decoupledGram a b := by
  have hL :
      (sumDiffBasis m)ᵀ * gramBordered a b =
        Matrix.of fun r c =>
          match r, c with
          | Sum.inl (), Sum.inl () => 2 * (m : ℤ) + 1
          | Sum.inl (), Sum.inr (Sum.inl _) => 1 + seqSum a - seqSum b
          | Sum.inl (), Sum.inr (Sum.inr _) => seqSum a + seqSum b - 1
          | Sum.inr (Sum.inl _), Sum.inl () => 2 * seqSum a
          | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => pafSum a b (j - i)
          | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => pafSum a b (j - i)
          | Sum.inr (Sum.inr _), Sum.inl () => 2 * (1 - seqSum b)
          | Sum.inr (Sum.inr i), Sum.inr (Sum.inl j) => pafSum a b (j - i) + 2
          | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => -(pafSum a b (j - i) + 2) := by
    ext r c
    rcases r with ⟨⟩ | (i | i) <;> rcases c with ⟨⟩ | (j | j) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, gramBordered] <;> ring
  rw [hL]
  ext r c
  rcases r with ⟨⟩ | (i | i) <;> rcases c with ⟨⟩ | (j | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, sumDiffBasis, decoupledGram] <;> ring

noncomputable def dftRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

theorem dftRoot_pow_length (m : ℕ) [NeZero m] : dftRoot m ^ m = 1 := by
  unfold dftRoot
  rw [← Complex.exp_nat_mul]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hm]
  rw [h, Complex.exp_two_pi_mul_I]

theorem star_dftRoot_pow (m : ℕ) (k : ℕ) :
    star (dftRoot m ^ k) = Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) := by
  unfold dftRoot
  rw [← Complex.exp_nat_mul]
  change starRingEnd ℂ (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]
  ring

theorem dftRoot_pow_mul_conj (m : ℕ) (j k : ℕ) :
    star (dftRoot m ^ j) * (dftRoot m ^ k) =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (j : ℂ)) / (m : ℂ)) := by
  rw [star_dftRoot_pow, dftRoot, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem dft_geom_sum {m : ℕ} [NeZero m] (t u : Fin m) :
    ∑ j : Fin m, star (dftRoot m ^ (j.1 * t.1)) * (dftRoot m ^ (j.1 * u.1)) =
      if t = u then (m : ℂ) else 0 := by
  split_ifs with htu
  · subst htu
    have hterm : ∀ j : Fin m, star (dftRoot m ^ (j.1 * t.1)) * (dftRoot m ^ (j.1 * t.1)) = 1 := by
      intro j
      rw [dftRoot_pow_mul_conj]
      simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((u.1 : ℂ) - (t.1 : ℂ)) / (m : ℂ))
    have hterm : ∀ j : Fin m, star (dftRoot m ^ (j.1 * t.1)) * (dftRoot m ^ (j.1 * u.1)) = z ^ j.1 := by
      intro j
      rw [dftRoot_pow_mul_conj]
      change _ = (Complex.exp _) ^ j.1
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
    have hz_pow : z ^ m = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * ((u.1 : ℂ) - (t.1 : ℂ)) / (m : ℂ)) =
          ((u.1 : ℤ) - (t.1 : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        field_simp [hm]
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne : z ≠ 1 := by
      intro hz1
      dsimp [z] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk_eq : ((u.1 : ℂ) - (t.1 : ℂ)) / (m : ℂ) = (k : ℂ) := by
        have h1 : 2 * Real.pi * Complex.I * (((u.1 : ℂ) - (t.1 : ℂ)) / (m : ℂ)) =
            2 * Real.pi * Complex.I * (k : ℂ) := by
          calc 2 * Real.pi * Complex.I * (((u.1 : ℂ) - (t.1 : ℂ)) / (m : ℂ))
              = 2 * Real.pi * Complex.I * ((u.1 : ℂ) - (t.1 : ℂ)) / (m : ℂ) := by ring
            _ = k * (2 * Real.pi * Complex.I) := hk
            _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
        exact mul_left_cancel₀ hpi h1
      have hk_int : (u.1 : ℤ) - (t.1 : ℤ) = k * (m : ℤ) := by
        have h2 : ((u.1 : ℂ) - (t.1 : ℂ)) = (k : ℂ) * (m : ℂ) := by
          have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
          field_simp [hm_c] at hk_eq ⊢
          exact hk_eq
        exact_mod_cast h2
      have hut : (u.1 : ℤ) - (t.1 : ℤ) = 0 := by
        have hu : (u.1 : ℤ) < m := by exact_mod_cast u.isLt
        have ht : (t.1 : ℤ) < m := by exact_mod_cast t.isLt
        have hu0 : 0 ≤ (u.1 : ℤ) := Int.natCast_nonneg _
        have ht0 : 0 ≤ (t.1 : ℤ) := Int.natCast_nonneg _
        nlinarith [show k = 0 by nlinarith]
      apply htu
      ext
      omega
    rw [geom_sum_eq hz_ne, hz_pow, sub_self, zero_div]

noncomputable def dftMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j t => dftRoot m ^ (j.1 * t.1)

noncomputable def dftVector (m : ℕ) (c : Fin m → ℤ) (t : Fin m) : ℂ :=
  ∑ d : Fin m, (c d : ℂ) * dftRoot m ^ (d.1 * t.1)

theorem dftVector_zero (m : ℕ) [NeZero m] (c : Fin m → ℤ) :
    dftVector m c 0 = (seqSum c : ℂ) := by
  unfold dftVector seqSum
  simp

theorem dftRoot_pow_mod (m : ℕ) [NeZero m] (k : ℕ) :
    dftRoot m ^ (k % m) = dftRoot m ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, dftRoot_pow_length, one_pow, one_mul]

theorem sum_dftMatrix_col {m : ℕ} [NeZero m] (t : Fin m) :
    ∑ j : Fin m, dftMatrix m j t = if t = 0 then (m : ℂ) else 0 := by
  have h := dft_geom_sum (0 : Fin m) t
  have h0 : ∀ j : Fin m, star (dftRoot m ^ (j.1 * (0 : Fin m).1)) * dftRoot m ^ (j.1 * t.1) =
      dftMatrix m j t := by
    intro j
    simp [dftMatrix]
  simp_rw [h0] at h
  rw [h]
  by_cases ht : t = 0
  · subst ht; simp
  · have h0t : (0 : Fin m) ≠ t := Ne.symm ht
    simp [ht, h0t]

theorem sum_star_dftMatrix_col {m : ℕ} [NeZero m] (t : Fin m) :
    ∑ j : Fin m, star (dftMatrix m j t) = if t = 0 then (m : ℂ) else 0 := by
  have h := dft_geom_sum t (0 : Fin m)
  have h0 : ∀ j : Fin m, star (dftRoot m ^ (j.1 * t.1)) * dftRoot m ^ (j.1 * (0 : Fin m).1) =
      star (dftMatrix m j t) := by
    intro j
    simp [dftMatrix]
  simp_rw [h0] at h
  exact h

theorem circulant_mul_dft_col {m : ℕ} [NeZero m] (c : Fin m → ℤ) (i t : Fin m) :
    ∑ j : Fin m, (c (j - i) : ℂ) * dftMatrix m j t = dftMatrix m i t * dftVector m c t := by
  unfold dftMatrix dftVector
  simp only [Matrix.of_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
  change (c (j - i) : ℂ) * dftRoot m ^ (j.1 * t.1) =
    dftRoot m ^ (i.1 * t.1) * ((c (j - i) : ℂ) * dftRoot m ^ ((j - i).1 * t.1))
  have hj : j = j - i + i := (sub_add_cancel j i).symm
  have hpow : dftRoot m ^ (j.1 * t.1) = dftRoot m ^ (i.1 * t.1) * dftRoot m ^ ((j - i).1 * t.1) := by
    conv_lhs => rw [hj]
    rw [← dftRoot_pow_mod m ((j - i + i).1 * t.1)]
    have hmod : ((j - i + i).1 * t.1) % m = ((i.1 + (j - i).1) * t.1) % m := by
      have hadd : (j - i + i).1 % m = (i.1 + (j - i).1) % m := by
        rw [Fin.val_add, Nat.mod_mod, Nat.add_comm]
      rw [Nat.mul_mod, hadd, ← Nat.mul_mod]
    rw [hmod, dftRoot_pow_mod, Nat.add_mul, pow_add]
  rw [hpow]
  ring

theorem conj_dft_circulant_dft {m : ℕ} [NeZero m] (c : Fin m → ℤ) (t u : Fin m) :
    (∑ i : Fin m, star (dftMatrix m i t) * ∑ j : Fin m, (c (j - i) : ℂ) * dftMatrix m j u) =
      if t = u then (m : ℂ) * dftVector m c u else 0 := by
  simp_rw [circulant_mul_dft_col c _ u, ← mul_assoc, ← Finset.sum_mul]
  have hgeom : (∑ i : Fin m, star (dftMatrix m i t) * dftMatrix m i u) =
      if t = u then (m : ℂ) else 0 := dft_geom_sum t u
  rw [hgeom]
  split_ifs <;> ring

/-! ## Section 3: Exact Block-Diagonal Determinant Identity and Wiener–Khinchin Cosine Formula -/

noncomputable def dftBlock (m : ℕ) :
    Matrix (Unit ⊕ Fin m ⊕ Fin m) (Unit ⊕ Fin m ⊕ Fin m) ℂ :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl (), Sum.inl () => 1
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inl t) => dftMatrix m j t
    | Sum.inr (Sum.inr j), Sum.inr (Sum.inr t) => dftMatrix m j t
    | _, _ => 0

def dftBlockDiag (m : ℕ) : Unit ⊕ Fin m ⊕ Fin m → ℂ
  | Sum.inl () => 1
  | Sum.inr _ => (m : ℂ)

theorem conjTranspose_mul_dftBlock (m : ℕ) [NeZero m] :
    (dftBlock m)ᴴ * dftBlock m = Matrix.diagonal (dftBlockDiag m) := by
  ext r c
  rcases r with ⟨⟩ | (t | t) <;> rcases c with ⟨⟩ | (u | u)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, dftBlockDiag, Matrix.diagonal]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, dftBlockDiag, Matrix.diagonal]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, dftBlockDiag, Matrix.diagonal]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, dftBlockDiag, Matrix.diagonal]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.conjTranspose_apply, dftBlock, Matrix.of_apply, mul_zero, zero_add, add_zero,
      Finset.sum_const_zero]
    change (∑ j : Fin m, star (dftRoot m ^ (j.1 * t.1)) * dftRoot m ^ (j.1 * u.1)) = _
    rw [dft_geom_sum]
    by_cases htu : t = u
    · subst htu; simp [Matrix.diagonal, dftBlockDiag]
    · simp [Matrix.diagonal, htu]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, dftBlockDiag, Matrix.diagonal]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, dftBlockDiag, Matrix.diagonal]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, dftBlockDiag, Matrix.diagonal]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.conjTranspose_apply, dftBlock, Matrix.of_apply, mul_zero, zero_add,
      Finset.sum_const_zero]
    change (∑ j : Fin m, star (dftRoot m ^ (j.1 * t.1)) * dftRoot m ^ (j.1 * u.1)) = _
    rw [dft_geom_sum]
    by_cases htu : t = u
    · subst htu; simp [Matrix.diagonal, dftBlockDiag]
    · simp [Matrix.diagonal, htu]

theorem det_conjTranspose_mul_dftBlock (m : ℕ) [NeZero m] :
    (dftBlock m)ᴴ.det * (dftBlock m).det = (m : ℂ) ^ (m + m) := by
  rw [← Matrix.det_mul, conjTranspose_mul_dftBlock, Matrix.det_diagonal]
  simp [Fintype.prod_sum_type, dftBlockDiag, Finset.prod_const, Fintype.card_fin, pow_add]

noncomputable def spectralGram {m : ℕ} [NeZero m] (a b : Fin m → ℤ) :
    Matrix (Unit ⊕ Fin m ⊕ Fin m) (Unit ⊕ Fin m ⊕ Fin m) ℂ :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl (), Sum.inl () => 2 * (m : ℂ) + 1
    | Sum.inl (), Sum.inr (Sum.inl u) => if u = 0 then 2 * (seqSum a : ℂ) * (m : ℂ) else 0
    | Sum.inl (), Sum.inr (Sum.inr u) => if u = 0 then 2 * (1 - (seqSum b : ℂ)) * (m : ℂ) else 0
    | Sum.inr (Sum.inl t), Sum.inl () => if t = 0 then 2 * (seqSum a : ℂ) * (m : ℂ) else 0
    | Sum.inr (Sum.inr t), Sum.inl () => if t = 0 then 2 * (1 - (seqSum b : ℂ)) * (m : ℂ) else 0
    | Sum.inr (Sum.inl t), Sum.inr (Sum.inl u) =>
        if t = u then 2 * (m : ℂ) * dftVector m (pafSum a b) u else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr t), Sum.inr (Sum.inr u) =>
        if t = u then
          2 * (m : ℂ) * dftVector m (pafSum a b) u + (if u = 0 then 4 * (m : ℂ) ^ 2 else 0)
        else 0

theorem dftBlock_conj_decoupledGram {m : ℕ} [NeZero m] (a b : Fin m → ℤ) :
    (dftBlock m)ᴴ * (decoupledGram a b).map (Int.cast : ℤ → ℂ) * dftBlock m =
      spectralGram a b := by
  let D := (decoupledGram a b).map (Int.cast : ℤ → ℂ)
  have hR :
      D * dftBlock m =
        Matrix.of fun r c =>
          match r, c with
          | Sum.inl (), Sum.inl () => 2 * (m : ℂ) + 1
          | Sum.inl (), Sum.inr (Sum.inl u) => if u = 0 then 2 * (seqSum a : ℂ) * (m : ℂ) else 0
          | Sum.inl (), Sum.inr (Sum.inr u) =>
              if u = 0 then 2 * (1 - (seqSum b : ℂ)) * (m : ℂ) else 0
          | Sum.inr (Sum.inl _), Sum.inl () => 2 * (seqSum a : ℂ)
          | Sum.inr (Sum.inr _), Sum.inl () => 2 * (1 - (seqSum b : ℂ))
          | Sum.inr (Sum.inl i), Sum.inr (Sum.inl u) =>
              2 * dftMatrix m i u * dftVector m (pafSum a b) u
          | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
          | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr i), Sum.inr (Sum.inr u) =>
              2 * dftMatrix m i u * dftVector m (pafSum a b) u +
                (if u = 0 then 4 * (m : ℂ) else 0) := by
    ext r c
    rcases r with ⟨⟩ | (i | i) <;> rcases c with ⟨⟩ | (u | u)
    · simp [D, Matrix.mul_apply, Fintype.sum_sum_type, decoupledGram, dftBlock]
    · simp only [D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.map_apply,
        decoupledGram, dftBlock, Matrix.of_apply, mul_zero, zero_add, add_zero,
        Finset.sum_const_zero]
      push_cast
      rw [← Finset.mul_sum, sum_dftMatrix_col]
      split_ifs <;> ring
    · simp only [D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.map_apply,
        decoupledGram, dftBlock, Matrix.of_apply, mul_zero, zero_add, Finset.sum_const_zero]
      push_cast
      rw [← Finset.mul_sum, sum_dftMatrix_col]
      split_ifs <;> ring
    · simp [D, Matrix.mul_apply, Fintype.sum_sum_type, decoupledGram, dftBlock]
    · simp only [D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.map_apply,
        decoupledGram, dftBlock, Matrix.of_apply, mul_zero, zero_add, add_zero,
        Finset.sum_const_zero]
      push_cast
      have hsum : (∑ x : Fin m, 2 * (pafSum a b (x - i) : ℂ) * dftMatrix m x u) =
          2 * ∑ x : Fin m, (pafSum a b (x - i) : ℂ) * dftMatrix m x u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsum, circulant_mul_dft_col]
      ring
    · simp [D, Matrix.mul_apply, Fintype.sum_sum_type, decoupledGram, dftBlock]
    · simp [D, Matrix.mul_apply, Fintype.sum_sum_type, decoupledGram, dftBlock]
    · simp [D, Matrix.mul_apply, Fintype.sum_sum_type, decoupledGram, dftBlock]
    · simp only [D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.map_apply,
        decoupledGram, dftBlock, Matrix.of_apply, mul_zero, zero_add, Finset.sum_const_zero]
      push_cast
      have hsplit :
          (∑ x : Fin m, (2 * (pafSum a b (x - i) : ℂ) + 4) * dftMatrix m x u) =
            2 * (∑ x : Fin m, (pafSum a b (x - i) : ℂ) * dftMatrix m x u) +
              4 * (∑ x : Fin m, dftMatrix m x u) := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsplit, circulant_mul_dft_col, sum_dftMatrix_col]
      split_ifs <;> ring
  rw [Matrix.mul_assoc, hR]
  ext r c
  rcases r with ⟨⟩ | (t | t) <;> rcases c with ⟨⟩ | (u | u)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, spectralGram]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, spectralGram]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, spectralGram]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.conjTranspose_apply, dftBlock, Matrix.of_apply, star_zero, zero_mul, zero_add,
      add_zero, Finset.sum_const_zero, spectralGram]
    rw [← Finset.sum_mul, sum_star_dftMatrix_col]
    split_ifs <;> ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.conjTranspose_apply, dftBlock, Matrix.of_apply, star_zero, zero_mul, zero_add,
      add_zero, Finset.sum_const_zero, spectralGram]
    have hpull :
        (∑ x : Fin m, star (dftMatrix m x t) *
            (2 * dftMatrix m x u * dftVector m (pafSum a b) u)) =
          2 * (∑ x : Fin m, star (dftRoot m ^ (x.1 * t.1)) * dftRoot m ^ (x.1 * u.1)) *
            dftVector m (pafSum a b) u := by
      simp_rw [dftMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull, dft_geom_sum]
    split_ifs <;> ring
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, spectralGram]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.conjTranspose_apply, dftBlock, Matrix.of_apply, star_zero, zero_mul, zero_add,
      Finset.sum_const_zero, spectralGram]
    rw [← Finset.sum_mul, sum_star_dftMatrix_col]
    split_ifs <;> ring
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, dftBlock, spectralGram]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.conjTranspose_apply, dftBlock, Matrix.of_apply, star_zero, zero_mul, zero_add,
      Finset.sum_const_zero, spectralGram]
    have hpull :
        (∑ x : Fin m, star (dftMatrix m x t) *
            (2 * dftMatrix m x u * dftVector m (pafSum a b) u +
              (if u = 0 then 4 * (m : ℂ) else 0))) =
          2 * (∑ x : Fin m, star (dftRoot m ^ (x.1 * t.1)) * dftRoot m ^ (x.1 * u.1)) *
              dftVector m (pafSum a b) u +
            (∑ x : Fin m, star (dftMatrix m x t)) * (if u = 0 then 4 * (m : ℂ) else 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      simp_rw [dftMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull, dft_geom_sum, sum_star_dftMatrix_col]
    by_cases htu : t = u
    · subst htu
      simp only [↓reduceIte]
      split_ifs <;> ring
    · by_cases ht0 : t = 0
      · subst ht0
        have hu0 : u ≠ 0 := fun h => htu h.symm
        simp [htu, hu0]
      · simp [htu, ht0]

def zeroNonzeroEquiv (k : ℕ) :
    Fin 3 ⊕ (Fin k ⊕ Fin k) ≃ Unit ⊕ Fin (k + 1) ⊕ Fin (k + 1) where
  toFun
    | Sum.inl c =>
        if c = 0 then Sum.inl ()
        else if c = 1 then Sum.inr (Sum.inl 0)
        else Sum.inr (Sum.inr 0)
    | Sum.inr (Sum.inl t) => Sum.inr (Sum.inl t.succ)
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr t.succ)
  invFun
    | Sum.inl () => Sum.inl 0
    | Sum.inr (Sum.inl u) => Fin.cases (Sum.inl 1) (fun t => Sum.inr (Sum.inl t)) u
    | Sum.inr (Sum.inr u) => Fin.cases (Sum.inl 2) (fun t => Sum.inr (Sum.inr t)) u
  left_inv x := by
    rcases x with c | (t | t)
    · fin_cases c <;> simp
    · simp
    · simp
  right_inv y := by
    rcases y with ⟨⟩ | (u | u)
    · rfl
    · refine Fin.cases ?_ ?_ u <;> simp
    · refine Fin.cases ?_ ?_ u <;> simp

noncomputable def zeroModeMatrix {k : ℕ} (a b : Fin (k + 1) → ℤ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let mC : ℂ := (k + 1 : ℕ)
  let αC : ℂ := (seqSum a : ℂ)
  let βC : ℂ := (seqSum b : ℂ)
  let lamZero : ℂ := dftVector (k + 1) (pafSum a b) 0
  ![![2 * mC + 1, 2 * αC * mC, 2 * (1 - βC) * mC],
    ![2 * αC * mC, 2 * mC * lamZero, 0],
    ![2 * (1 - βC) * mC, 0, 2 * mC * lamZero + 4 * mC ^ 2]]

noncomputable def nonzeroModeDiag {k : ℕ} (a b : Fin (k + 1) → ℤ) :
    Fin k ⊕ Fin k → ℂ
  | Sum.inl t => 2 * ((k + 1 : ℕ) : ℂ) * dftVector (k + 1) (pafSum a b) t.succ
  | Sum.inr t => 2 * ((k + 1 : ℕ) : ℂ) * dftVector (k + 1) (pafSum a b) t.succ

theorem spectralGram_submatrix_zeroNonzero {k : ℕ} (a b : Fin (k + 1) → ℤ) :
    (spectralGram a b).submatrix (zeroNonzeroEquiv k) (zeroNonzeroEquiv k) =
      Matrix.fromBlocks (zeroModeMatrix a b) 0 0 (Matrix.diagonal (nonzeroModeDiag a b)) := by
  have hzero_ne : ∀ t : Fin k, (0 : Fin (k + 1)) ≠ t.succ := fun t => (Fin.succ_ne_zero t).symm
  ext r c
  rcases r with c1 | (t1 | t1) <;> rcases c with c2 | (t2 | t2)
  · fin_cases c1 <;> fin_cases c2 <;>
      simp [zeroNonzeroEquiv, spectralGram, zeroModeMatrix, Matrix.fromBlocks]
  · fin_cases c1 <;>
      simp [zeroNonzeroEquiv, spectralGram, Matrix.fromBlocks, Fin.succ_ne_zero, hzero_ne]
  · fin_cases c1 <;>
      simp [zeroNonzeroEquiv, spectralGram, Matrix.fromBlocks, Fin.succ_ne_zero, hzero_ne]
  · fin_cases c2 <;>
      simp [zeroNonzeroEquiv, spectralGram, Matrix.fromBlocks, Fin.succ_ne_zero]
  · by_cases h : t1 = t2 <;>
      simp [h, zeroNonzeroEquiv, spectralGram, Matrix.fromBlocks, Matrix.diagonal, nonzeroModeDiag,
        Fin.succ_inj]
  · simp [zeroNonzeroEquiv, spectralGram, Matrix.fromBlocks, Matrix.diagonal]
  · fin_cases c2 <;>
      simp [zeroNonzeroEquiv, spectralGram, Matrix.fromBlocks, Fin.succ_ne_zero]
  · simp [zeroNonzeroEquiv, spectralGram, Matrix.fromBlocks, Matrix.diagonal]
  · by_cases h : t1 = t2 <;>
      simp [h, zeroNonzeroEquiv, spectralGram, Matrix.fromBlocks, Matrix.diagonal, nonzeroModeDiag,
        Fin.succ_inj, Fin.succ_ne_zero]

theorem dftVector_pafSum_zero {k : ℕ} (a b : Fin (k + 1) → ℤ) :
    dftVector (k + 1) (pafSum a b) 0 = (seqSum a : ℂ) ^ 2 + (seqSum b : ℂ) ^ 2 := by
  rw [dftVector_zero]
  have hsum : seqSum (pafSum a b) = (seqSum a) ^ 2 + (seqSum b) ^ 2 := by
    change (∑ s : Fin (k + 1), pafSum a b s) = (seqSum a) ^ 2 + (seqSum b) ^ 2
    unfold pafSum
    rw [Finset.sum_add_distrib, sum_paf_eq_sq_seqSum, sum_paf_eq_sq_seqSum]
  rw [hsum]
  push_cast
  rfl

theorem det_zeroModeMatrix {k : ℕ} (a b : Fin (k + 1) → ℤ) :
    (zeroModeMatrix a b).det =
      (2 * ((k + 1 : ℕ) : ℂ)) ^ 2 *
        ((seqSum a : ℂ) ^ 2 + (seqSum b : ℂ) ^ 2 + 2 * ((k + 1 : ℕ) : ℂ) * (seqSum b : ℂ)) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [zeroModeMatrix, dftVector_pafSum_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

theorem sq_det_borderedBicirculant_complex {k : ℕ} (a b : Fin (k + 1) → ℤ) :
    ((borderedBicirculant a b).det : ℂ) ^ 2 =
      ((seqSum a : ℂ) ^ 2 + (seqSum b : ℂ) ^ 2 + 2 * ((k + 1 : ℕ) : ℂ) * (seqSum b : ℂ)) ^ 2 *
        (∏ t : Fin k, dftVector (k + 1) (pafSum a b) t.succ) ^ 2 := by
  let m := k + 1
  let mC : ℂ := (m : ℕ)
  have hgram_z :
      (sumDiffBasis m)ᵀ * ((borderedBicirculantSum a b)ᵀ * borderedBicirculantSum a b) *
          sumDiffBasis m = decoupledGram a b := by
    rw [transpose_mul_borderedBicirculantSum, sumDiff_mul_gramBordered]
  have hdet_dec :
      ((decoupledGram a b).det : ℂ) =
        (2 : ℂ) ^ (m + m) * ((borderedBicirculant a b).det : ℂ) ^ 2 := by
    have hz := congr_arg Matrix.det hgram_z
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_transpose] at hz
    have hz2 : (decoupledGram a b).det =
        (sumDiffBasis m).det ^ 2 * (borderedBicirculant a b).det ^ 2 := by
      rw [det_borderedBicirculant, ← hz]
      ring
    rw [det_sq_sumDiffBasis] at hz2
    exact_mod_cast hz2
  have hspec_det :
      (spectralGram a b).det = mC ^ (m + m) * ((decoupledGram a b).det : ℂ) := by
    have hc := congr_arg Matrix.det (dftBlock_conj_decoupledGram a b)
    rw [Matrix.det_mul, Matrix.det_mul] at hc
    have hmap : (((decoupledGram a b).map (Int.cast : ℤ → ℂ)).det) = ((decoupledGram a b).det : ℂ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℂ) (decoupledGram a b)).symm
    rw [hmap] at hc
    calc (spectralGram a b).det
        = ((dftBlock m)ᴴ.det * (dftBlock m).det) * ((decoupledGram a b).det : ℂ) := by
          rw [← hc]; ring
      _ = mC ^ (m + m) * ((decoupledGram a b).det : ℂ) := by
          rw [det_conjTranspose_mul_dftBlock]
  have hspec_blocks :
      (spectralGram a b).det =
        (zeroModeMatrix a b).det * (Matrix.diagonal (nonzeroModeDiag a b)).det := by
    rw [← Matrix.det_submatrix_equiv_self (zeroNonzeroEquiv k),
      spectralGram_submatrix_zeroNonzero, Matrix.det_fromBlocks_zero₂₁]
  have hdiag_det :
      (Matrix.diagonal (nonzeroModeDiag a b)).det =
        (2 * mC) ^ (k + k) * (∏ t : Fin k, dftVector m (pafSum a b) t.succ) ^ 2 := by
    rw [Matrix.det_diagonal]
    simp only [Fintype.prod_sum_type, nonzeroModeDiag, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hdet_dec] at hspec_det
  rw [hspec_blocks, det_zeroModeMatrix, hdiag_det] at hspec_det
  have hfactor_lhs :
      mC ^ (m + m) * ((2 : ℂ) ^ (m + m) * ((borderedBicirculant a b).det : ℂ) ^ 2) =
        (2 * mC) ^ (m + m) * ((borderedBicirculant a b).det : ℂ) ^ 2 := by
    rw [mul_pow]
    ring
  have hfactor_rhs :
      (2 * mC) ^ 2 *
          ((seqSum a : ℂ) ^ 2 + (seqSum b : ℂ) ^ 2 + 2 * mC * (seqSum b : ℂ)) ^ 2 *
          ((2 * mC) ^ (k + k) * (∏ t : Fin k, dftVector m (pafSum a b) t.succ) ^ 2) =
        (2 * mC) ^ (m + m) *
          (((seqSum a : ℂ) ^ 2 + (seqSum b : ℂ) ^ 2 + 2 * mC * (seqSum b : ℂ)) ^ 2 *
            (∏ t : Fin k, dftVector m (pafSum a b) t.succ) ^ 2) := by
    have hexp : 2 + (k + k) = m + m := by omega
    calc (2 * mC) ^ 2 *
            ((seqSum a : ℂ) ^ 2 + (seqSum b : ℂ) ^ 2 + 2 * mC * (seqSum b : ℂ)) ^ 2 *
            ((2 * mC) ^ (k + k) * (∏ t : Fin k, dftVector m (pafSum a b) t.succ) ^ 2)
        = ((2 * mC) ^ 2 * (2 * mC) ^ (k + k)) *
            (((seqSum a : ℂ) ^ 2 + (seqSum b : ℂ) ^ 2 + 2 * mC * (seqSum b : ℂ)) ^ 2 *
              (∏ t : Fin k, dftVector m (pafSum a b) t.succ) ^ 2) := by ring
      _ = (2 * mC) ^ (m + m) *
            (((seqSum a : ℂ) ^ 2 + (seqSum b : ℂ) ^ 2 + 2 * mC * (seqSum b : ℂ)) ^ 2 *
              (∏ t : Fin k, dftVector m (pafSum a b) t.succ) ^ 2) := by
          rw [← pow_add, hexp]
  rw [hfactor_lhs, hfactor_rhs] at hspec_det
  have hne : (2 * mC) ^ (m + m) ≠ 0 := by
    apply pow_ne_zero
    have hm_ne : mC ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact mul_ne_zero two_ne_zero hm_ne
  exact mul_left_cancel₀ hne hspec_det.symm

/-! ## Section 4: Wiener–Khinchin Cosine-Product Formula for Odd Block Length `2 * h + 1` -/

theorem dftRoot_add_complement (m : ℕ) [NeZero m] (k r : ℕ) (hle : k ≤ m * r) :
    dftRoot m ^ k + dftRoot m ^ (m * r - k) =
      ((2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
  have hmul1 : dftRoot m ^ k * dftRoot m ^ (m * r - k) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hle, pow_mul, dftRoot_pow_length, one_pow]
  have hmul2 : dftRoot m ^ k * star (dftRoot m ^ k) = 1 := by
    rw [mul_comm, dftRoot_pow_mul_conj]
    simp
  have hne : dftRoot m ^ k ≠ 0 := by
    unfold dftRoot
    exact pow_ne_zero k (Complex.exp_ne_zero _)
  have hstar : dftRoot m ^ (m * r - k) = star (dftRoot m ^ k) :=
    mul_left_cancel₀ hne (hmul1.trans hmul2.symm)
  rw [hstar]
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
  have hexp : dftRoot m ^ k = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold dftRoot
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  change ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) +
      (starRingEnd ℂ) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
    ((2 * Real.cos θ : ℝ) : ℂ)
  rw [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  ring

def oddLagEquiv (h : ℕ) : Unit ⊕ (Fin h ⊕ Fin h) ≃ Fin (2 * h + 1) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (Sum.inl s) => ⟨s.1 + 1, by omega⟩
    | Sum.inr (Sum.inr s) => ⟨2 * h - s.1, by omega⟩
  invFun d :=
    if _ : d.1 = 0 then Sum.inl ()
    else if _ : d.1 ≤ h then Sum.inr (Sum.inl ⟨d.1 - 1, by omega⟩)
    else Sum.inr (Sum.inr ⟨2 * h - d.1, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟩ | (s | s)
    · simp
    · have hle : s.1 + 1 ≤ h := by omega
      simp [hle]
    · have hne : 2 * h - s.1 ≠ 0 := by omega
      have hnle : ¬ (2 * h - s.1 ≤ h) := by omega
      simp only [hne, ↓reduceDIte, hnle, Sum.inr.injEq]
      ext
      dsimp
      omega
  right_inv d := by
    by_cases hd0 : d.1 = 0
    · simp only [hd0, ↓reduceDIte]
      ext
      exact hd0.symm
    · by_cases hd1 : d.1 ≤ h
      · simp only [hd0, ↓reduceDIte, hd1]
        ext
        dsimp
        omega
      · simp only [hd0, ↓reduceDIte, hd1]
        ext
        dsimp
        omega

def evenFreqEquiv (h : ℕ) : Fin h ⊕ Fin h ≃ Fin (2 * h) where
  toFun
    | Sum.inl u => ⟨u.1, by omega⟩
    | Sum.inr u => ⟨2 * h - 1 - u.1, by omega⟩
  invFun t :=
    if ht : t.1 < h then Sum.inl ⟨t.1, ht⟩
    else Sum.inr ⟨2 * h - 1 - t.1, by omega⟩
  left_inv x := by
    rcases x with u | u
    · simp [u.isLt]
    · have hnlt : ¬ (2 * h - 1 - u.1 < h) := by omega
      simp only [hnlt, ↓reduceDIte, Sum.inr.injEq]
      ext
      dsimp
      omega
  right_inv t := by
    by_cases ht : t.1 < h
    · simp [ht]
    · simp only [ht, ↓reduceDIte]
      ext
      dsimp
      omega

/-- Real Wiener–Khinchin cosine eigenvalue at frequency `t : Fin (2 * h + 1)`. -/
noncomputable def wienerEigenvalue {h : ℕ} (a b : Fin (2 * h + 1) → ℤ)
    (t : Fin (2 * h + 1)) : ℝ :=
  2 * ((2 * h + 1 : ℕ) : ℝ) +
    2 * ∑ s : Fin h, (pafSum a b ⟨s.1 + 1, by omega⟩ : ℝ) *
      Real.cos (2 * Real.pi * (((s.1 + 1) * t.1 : ℕ) : ℝ) / ((2 * h + 1 : ℕ) : ℝ))

theorem dftVector_pafSum_odd {h : ℕ} {a b : Fin (2 * h + 1) → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (t : Fin (2 * h + 1)) :
    dftVector (2 * h + 1) (pafSum a b) t = (wienerEigenvalue a b t : ℂ) := by
  unfold dftVector
  rw [← Equiv.sum_comp (oddLagEquiv h)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, oddLagEquiv, Equiv.coe_fn_mk]
  have hzero : (pafSum a b ⟨0, by omega⟩ : ℂ) * dftRoot (2 * h + 1) ^ (0 * t.1) =
      2 * ((2 * h + 1 : ℕ) : ℂ) := by
    have h0 : (⟨0, by omega⟩ : Fin (2 * h + 1)) = 0 := rfl
    rw [h0, pafSum_zero_of_sign ha hb, zero_mul, pow_zero, mul_one]
    push_cast
    rfl
  rw [hzero, ← Finset.sum_add_distrib]
  have hpair :
      ∀ s : Fin h,
        (pafSum a b ⟨s.1 + 1, by omega⟩ : ℂ) * dftRoot (2 * h + 1) ^ ((s.1 + 1) * t.1) +
            (pafSum a b ⟨2 * h - s.1, by omega⟩ : ℂ) *
              dftRoot (2 * h + 1) ^ ((2 * h - s.1) * t.1) =
          (2 : ℂ) * ((pafSum a b ⟨s.1 + 1, by omega⟩ : ℝ) : ℂ) *
            (Real.cos (2 * Real.pi * (((s.1 + 1) * t.1 : ℕ) : ℝ) /
              ((2 * h + 1 : ℕ) : ℝ)) : ℂ) := by
    intro s
    let sP : Fin (2 * h + 1) := ⟨s.1 + 1, by omega⟩
    let sN : Fin (2 * h + 1) := ⟨2 * h - s.1, by omega⟩
    have hneg : sN = -sP := by
      apply eq_neg_of_add_eq_zero_right
      ext
      simp only [Fin.val_add, Fin.val_zero, sP, sN]
      have hsum : s.1 + 1 + (2 * h - s.1) = 2 * h + 1 := by omega
      rw [hsum, Nat.mod_self]
    have hpaf : pafSum a b sN = pafSum a b sP := by
      rw [hneg]
      unfold pafSum
      rw [paf_neg, paf_neg]
    change (pafSum a b sP : ℂ) * dftRoot (2 * h + 1) ^ ((s.1 + 1) * t.1) +
        (pafSum a b sN : ℂ) * dftRoot (2 * h + 1) ^ ((2 * h - s.1) * t.1) = _
    rw [hpaf, ← mul_add]
    have hsub : (2 * h - s.1) * t.1 = (2 * h + 1) * t.1 - (s.1 + 1) * t.1 := by
      have heq : 2 * h - s.1 = (2 * h + 1) - (s.1 + 1) := by omega
      rw [heq, Nat.sub_mul]
    have hle : (s.1 + 1) * t.1 ≤ (2 * h + 1) * t.1 :=
      Nat.mul_le_mul_right t.1 (by omega)
    rw [hsub, dftRoot_add_complement (2 * h + 1) ((s.1 + 1) * t.1) t.1 hle]
    push_cast
    ring
  simp_rw [hpair]
  unfold wienerEigenvalue
  push_cast
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => by ring

theorem wienerEigenvalue_symm {h : ℕ} (a b : Fin (2 * h + 1) → ℤ) (u : Fin h) :
    wienerEigenvalue a b ⟨2 * h - u.1, by omega⟩ =
      wienerEigenvalue a b ⟨u.1 + 1, by omega⟩ := by
  unfold wienerEigenvalue
  congr 2
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have hm : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have harg :
      2 * Real.pi * (((s.1 + 1) * (2 * h - u.1) : ℕ) : ℝ) / ((2 * h + 1 : ℕ) : ℝ) =
        -(2 * Real.pi * (((s.1 + 1) * (u.1 + 1) : ℕ) : ℝ) / ((2 * h + 1 : ℕ) : ℝ)) +
          ((s.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hnat : ((s.1 + 1) * (2 * h - u.1) : ℕ) + (s.1 + 1) * (u.1 + 1) =
        (s.1 + 1) * (2 * h + 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hreal : (((s.1 + 1) * (2 * h - u.1) : ℕ) : ℝ) =
        ((s.1 + 1 : ℕ) : ℝ) * ((2 * h + 1 : ℕ) : ℝ) -
          (((s.1 + 1) * (u.1 + 1) : ℕ) : ℝ) := by
      have hr : (((s.1 + 1) * (2 * h - u.1) : ℕ) : ℝ) +
          (((s.1 + 1) * (u.1 + 1) : ℕ) : ℝ) =
          ((s.1 + 1 : ℕ) : ℝ) * ((2 * h + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hreal]
    field_simp [hm]
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- **Wiener–Khinchin Cosine-Product Determinant Formula** for odd-order `4 * h + 3`
bordered bicirculants `borderedBicirculant a b`. -/
theorem abs_det_borderedBicirculant_odd {h : ℕ} {a b : Fin (2 * h + 1) → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1) :
    |((borderedBicirculant a b).det : ℝ)| =
      |(seqSum a : ℝ) ^ 2 + (seqSum b : ℝ) ^ 2 +
          2 * ((2 * h + 1 : ℕ) : ℝ) * (seqSum b : ℝ)| *
        ∏ u : Fin h, (wienerEigenvalue a b ⟨u.1 + 1, by omega⟩) ^ 2 := by
  have hC := sq_det_borderedBicirculant_complex (k := 2 * h) a b
  have hdft : ∀ t : Fin (2 * h),
      dftVector (2 * h + 1) (pafSum a b) t.succ = (wienerEigenvalue a b t.succ : ℂ) :=
    fun t => dftVector_pafSum_odd ha hb t.succ
  simp_rw [hdft] at hC
  have hprod_pair :
      (∏ t : Fin (2 * h), wienerEigenvalue a b t.succ) =
        ∏ u : Fin h, (wienerEigenvalue a b ⟨u.1 + 1, by omega⟩) ^ 2 := by
    rw [← Equiv.prod_comp (evenFreqEquiv h), Fintype.prod_sum_type]
    have hL : (∏ u : Fin h, wienerEigenvalue a b ((evenFreqEquiv h (Sum.inl u)).succ)) =
        ∏ u : Fin h, wienerEigenvalue a b ⟨u.1 + 1, by omega⟩ := rfl
    have hR : (∏ u : Fin h, wienerEigenvalue a b ((evenFreqEquiv h (Sum.inr u)).succ)) =
        ∏ u : Fin h, wienerEigenvalue a b ⟨u.1 + 1, by omega⟩ := by
      refine Finset.prod_congr rfl fun u _ => ?_
      have hsucc : (evenFreqEquiv h (Sum.inr u)).succ = ⟨2 * h - u.1, by omega⟩ := by
        ext
        simp only [Fin.val_succ, evenFreqEquiv, Equiv.coe_fn_mk]
        omega
      rw [hsucc, wienerEigenvalue_symm]
    rw [hL, hR, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => (sq _).symm
  let detZ : ℤ := (borderedBicirculant a b).det
  change (detZ : ℂ) ^ 2 = _ at hC
  have hR_sq :
      (detZ : ℝ) ^ 2 =
        (((seqSum a : ℝ) ^ 2 + (seqSum b : ℝ) ^ 2 +
            2 * ((2 * h + 1 : ℕ) : ℝ) * (seqSum b : ℝ)) *
          ∏ u : Fin h, (wienerEigenvalue a b ⟨u.1 + 1, by omega⟩) ^ 2) ^ 2 := by
    rw [← hprod_pair]
    apply Complex.ofReal_injective
    push_cast
    rw [mul_pow]
    simpa [Nat.cast_add, Nat.cast_mul] using hC
  let lhsR : ℝ := (detZ : ℝ)
  let rhsR : ℝ := ((seqSum a : ℝ) ^ 2 + (seqSum b : ℝ) ^ 2 +
      2 * ((2 * h + 1 : ℕ) : ℝ) * (seqSum b : ℝ)) *
    ∏ u : Fin h, (wienerEigenvalue a b ⟨u.1 + 1, by omega⟩) ^ 2
  have habs : |lhsR| = |rhsR| := by
    have hsq_abs : |lhsR| ^ 2 = |rhsR| ^ 2 := by
      rw [sq_abs, sq_abs]
      exact hR_sq
    nlinarith [abs_nonneg lhsR, abs_nonneg rhsR]
  dsimp [lhsR, rhsR] at habs
  rw [habs, abs_mul]
  have hnonneg : 0 ≤ ∏ u : Fin h, (wienerEigenvalue a b ⟨u.1 + 1, by omega⟩) ^ 2 :=
    Finset.prod_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg hnonneg]

theorem hadamardMaxDetLowerBound_of_wienerLowerBounds {h : ℕ}
    {a b : Fin (2 * h + 1) → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (low : Fin h → ℝ)
    (hlow_nonneg : ∀ u : Fin h, 0 ≤ low u)
    (hlow_le : ∀ u : Fin h, low u ≤ wienerEigenvalue a b ⟨u.1 + 1, by omega⟩)
    (D : ℕ)
    (hD : (D : ℝ) ≤
      |(seqSum a : ℝ) ^ 2 + (seqSum b : ℝ) ^ 2 +
          2 * ((2 * h + 1 : ℕ) : ℝ) * (seqSum b : ℝ)| *
        ∏ u : Fin h, (low u) ^ 2) :
    HadamardMaxDetLowerBound (1 + (2 * h + 1) + (2 * h + 1)) D := by
  refine ⟨borderedBicirculant a b, isSignMatrix_borderedBicirculant ha hb, ?_⟩
  have hprod_le :
      (∏ u : Fin h, (low u) ^ 2) ≤
        ∏ u : Fin h, (wienerEigenvalue a b ⟨u.1 + 1, by omega⟩) ^ 2 := by
    have hind : ∀ s : Finset (Fin h),
        (∏ u ∈ s, (low u) ^ 2) ≤
          ∏ u ∈ s, (wienerEigenvalue a b ⟨u.1 + 1, by omega⟩) ^ 2 := by
      intro s
      refine Finset.induction_on s (by simp) fun u s hu ih => ?_
      rw [Finset.prod_insert hu, Finset.prod_insert hu]
      exact mul_le_mul (pow_le_pow_left₀ (hlow_nonneg u) (hlow_le u) 2) ih
        (Finset.prod_nonneg fun v _ => sq_nonneg (low v)) (sq_nonneg _)
    exact hind Finset.univ
  have hdet_le : (D : ℝ) ≤ |((borderedBicirculant a b).det : ℝ)| := by
    rw [abs_det_borderedBicirculant_odd ha hb]
    refine hD.trans ?_
    exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
  have hnatAbs : |((borderedBicirculant a b).det : ℝ)| =
      (((borderedBicirculant a b).det.natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hnatAbs] at hdet_le
  exact Nat.cast_le.mp hdet_le

end TruthMines.Results.HadamardMaximalDeterminant
