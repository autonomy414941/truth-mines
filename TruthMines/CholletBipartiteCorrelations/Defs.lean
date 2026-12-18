import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Complex.Basic
import TruthMines.Core.LinearAlgebra.Permanent

/-!
# Definitions, Normalization, and Bipartite Block Form

Basic objects and matrix reductions for the strong self-conjugate permanent inequality on
bipartite supports:

* `supportGraph A`: the simple off-diagonal support graph of a complex matrix `A`.
* `diagonalNormalization A`: the correlation matrix `c_{uv} = a_{uv} / √(a_{uu} a_{vv})`.
* `bipartiteBlock X`: the block matrix `fromBlocks 1 X Xᴴ 1`.
* `unitModulusBlock ω` and `IsDirectSumOfUnitAndTwoByTwoBlocks C`: the equality configurations.
* `norm_sq_le_diag_mul_diag`: the `2 × 2` principal-minor bound `‖A u v‖² ≤ (A u u).re * (A v v).re`.
* `exists_bipartiteBlock_reindex`: simultaneous permutation of a unit-diagonal PSD matrix with
  bipartite support into `bipartiteBlock X`.
* Schur-complement positivity `1 - Xᴴ * X ≥ 0`, `1 - X * Xᴴ ≥ 0` and Bessel row/column weight bounds.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.CholletBipartiteCorrelations

section Definitions

/-- The off-diagonal support graph of a square complex matrix `A`. For Hermitian matrices,
`Adj u v ↔ u ≠ v ∧ A u v ≠ 0`. -/
def supportGraph {ι : Type*} (A : Matrix ι ι ℂ) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ (A u v ≠ 0 ∨ A v u ≠ 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem supportGraph_adj_iff_of_isHermitian {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {u v : ι} :
    (supportGraph A).Adj u v ↔ u ≠ v ∧ A u v ≠ 0 := by
  have hsym : A v u = star (A u v) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA v) u).symm
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · refine ⟨hne, fun h0 => h ?_⟩
      simp [hsym, h0]
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

/-- The diagonal normalization `c_{uv} = a_{uv} / √(a_{uu} a_{vv})` of a complex matrix `A`,
using the real parts of the diagonal entries. -/
noncomputable def diagonalNormalization {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun u v =>
    A u v / ((Real.sqrt (A u u).re * Real.sqrt (A v v).re : ℝ) : ℂ)

/-- The canonical `2 × 2` block correlation matrix `fromBlocks 1 X Xᴴ 1` associated to a bipartite
cross-block `X : Matrix α β ℂ`. -/
def bipartiteBlock {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Matrix α β ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks 1 X Xᴴ 1

/-- The `2 × 2` correlation block `!![1, ω; star ω, 1]`. -/
def unitModulusBlock (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, ω; star ω, 1]

/-- A matrix `C` is permutationally equivalent to a direct sum of `2 × 2` unit-modulus correlation
blocks `!![1, ω_r; star ω_r, 1]` (`‖ω_r‖ = 1`) and `1 × 1` blocks `[1]`. -/
def IsDirectSumOfUnitAndTwoByTwoBlocks {ι : Type*} (C : Matrix ι ι ℂ) : Prop :=
  ∃ (k ℓ : ℕ) (ω : Fin k → ℂ) (e : (Fin 2 × Fin k) ⊕ Fin ℓ ≃ ι),
    (∀ r, ‖ω r‖ = 1) ∧
    C.submatrix e e =
      Matrix.fromBlocks (Matrix.blockDiagonal (fun r => unitModulusBlock (ω r))) 0 0 1

/-- Squared modulus weight `y_{ij} = ‖X i j‖²`. -/
noncomputable def entryWeight {α β : Type*} (X : Matrix α β ℂ) (i : α) (j : β) : ℝ :=
  ‖X i j‖ ^ 2

/-- Row sum of squared moduli `r_i = ∑_j ‖X i j‖²`. -/
noncomputable def rowWeightSum {α β : Type*} [Fintype β] (X : Matrix α β ℂ) (i : α) : ℝ :=
  ∑ j : β, ‖X i j‖ ^ 2

/-- Row sum of fourth powers `s_i = ∑_j ‖X i j‖⁴`. -/
noncomputable def rowWeightSqSum {α β : Type*} [Fintype β] (X : Matrix α β ℂ) (i : α) : ℝ :=
  ∑ j : β, (‖X i j‖ ^ 2) ^ 2

/-- Column sum of squared moduli `c_j = ∑_i ‖X i j‖²`. -/
noncomputable def colWeightSum {α β : Type*} [Fintype α] (X : Matrix α β ℂ) (j : β) : ℝ :=
  ∑ i : α, ‖X i j‖ ^ 2

end Definitions

section ComplexHelpers

theorem star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_ofReal_norm_sq]

theorem hadamard_star_apply {ι : Type*} (A : Matrix ι ι ℂ) (u v : ι) :
    (A ⊙ A.map star) u v = ((‖A u v‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.hadamard_apply, Matrix.map_apply]
  exact mul_star_self_eq_ofReal_norm_sq (A u v)

theorem hadamard_star_eq_map_ofReal {ι : Type*} (A : Matrix ι ι ℂ) :
    A ⊙ A.map star = (Matrix.of fun u v => ‖A u v‖ ^ 2).map Complex.ofRealHom := by
  ext u v
  rw [hadamard_star_apply]
  rfl

theorem hadamard_star_permanent_eq_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (A ⊙ A.map star).permanent = (((Matrix.of fun u v => ‖A u v‖ ^ 2).permanent : ℝ) : ℂ) := by
  rw [hadamard_star_eq_map_ofReal, TruthMines.Core.permanent_map]
  rfl

theorem hadamard_star_permanent_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (A ⊙ A.map star).permanent.re = (Matrix.of fun u v => ‖A u v‖ ^ 2).permanent := by
  rw [hadamard_star_permanent_eq_ofReal, Complex.ofReal_re]

theorem hadamard_star_permanent_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (A ⊙ A.map star).permanent.im = 0 := by
  rw [hadamard_star_permanent_eq_ofReal, Complex.ofReal_im]

theorem hadamard_star_permanent_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    0 ≤ (A ⊙ A.map star).permanent.re := by
  rw [hadamard_star_permanent_re]
  exact TruthMines.Core.permanent_nonneg fun _ _ => sq_nonneg _

theorem one_le_hadamard_star_permanent_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hdiag : ∀ u, C u u = 1) :
    1 ≤ (C ⊙ C.map star).permanent.re := by
  rw [hadamard_star_permanent_re]
  have h1 : (1 : ℝ) = ∏ u : ι, (Matrix.of fun u v => ‖C u v‖ ^ 2) u u := by
    simp [hdiag]
  rw [h1]
  exact TruthMines.Core.prod_diag_le_permanent fun _ _ => sq_nonneg _

theorem hadamard_star_submatrix {ι κ : Type*} (A : Matrix ι ι ℂ) (e : κ → ι) :
    A.submatrix e e ⊙ (A.submatrix e e).map star = (A ⊙ A.map star).submatrix e e := by
  ext i j
  simp [Matrix.hadamard_apply]

end ComplexHelpers

section PosSemidefBasics

theorem diag_re_nonneg {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι) :
    0 ≤ (A u u).re :=
  (Complex.le_def.mp hA.diag_nonneg).1

theorem diag_im_eq_zero {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι) :
    (A u u).im = 0 :=
  ((Complex.le_def.mp hA.diag_nonneg).2).symm

theorem diag_eq_ofReal {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι) :
    A u u = ((A u u).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [diag_im_eq_zero hA u]

theorem diag_ne_zero_iff_re_pos {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u : ι) :
    A u u ≠ 0 ↔ 0 < (A u u).re := by
  have hnn : 0 ≤ (A u u).re := diag_re_nonneg hA u
  constructor
  · intro hne
    have hre : (A u u).re ≠ 0 := by
      intro h0
      apply hne
      rw [diag_eq_ofReal hA u, h0, Complex.ofReal_zero]
    exact lt_of_le_of_ne hnn hre.symm
  · intro hpos h0
    have : (A u u).re = 0 := by rw [h0, Complex.zero_re]
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-by-two principal minor bound for complex positive semidefinite matrices:
`‖A u v‖² ≤ (A u u).re * (A v v).re`. -/
theorem norm_sq_le_diag_mul_diag {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (u v : ι) :
    ‖A u v‖ ^ 2 ≤ (A u u).re * (A v v).re := by
  by_cases huv : u = v
  · subst huv
    conv_lhs => rw [diag_eq_ofReal hA u]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  · have hquad : ∀ a b : ℂ,
        0 ≤ ‖a‖ ^ 2 * (A u u).re + 2 * (star a * A u v * b).re + ‖b‖ ^ 2 * (A v v).re := by
      intro a b
      let x : ι → ℂ := Pi.single u a + Pi.single v b
      have hge : 0 ≤ (star x ⬝ᵥ A *ᵥ x).re :=
        (Complex.le_def.mp (hA.dotProduct_mulVec_nonneg x)).1
      have hmv : ∀ k : ι, (A *ᵥ x) k = A k u * a + A k v * b := by
        intro k
        simp only [x, Matrix.mulVec_add, Pi.add_apply]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hstarx : star x = Pi.single u (star a) + Pi.single v (star b) := by
        ext k
        simp [x, Pi.single_apply, apply_ite star]
      have hdot : star x ⬝ᵥ A *ᵥ x =
          star a * (A u u * a + A u v * b) + star b * (A v u * a + A v v * b) := by
        rw [hstarx, add_dotProduct]
        simp [dotProduct, Pi.single_apply, hmv]
      have hAvu : A v u = star (A u v) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.isHermitian v) u).symm
      have hdiag_u : star a * (A u u * a) = ((‖a‖ ^ 2 * (A u u).re : ℝ) : ℂ) := by
        conv_lhs => rw [diag_eq_ofReal hA u]
        calc
          star a * (((A u u).re : ℂ) * a) = (star a * a) * ((A u u).re : ℂ) := by ring
          _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * ((A u u).re : ℂ) := by rw [star_mul_self_eq_ofReal_norm_sq]
          _ = ((‖a‖ ^ 2 * (A u u).re : ℝ) : ℂ) := by push_cast; rfl
      have hdiag_v : star b * (A v v * b) = ((‖b‖ ^ 2 * (A v v).re : ℝ) : ℂ) := by
        conv_lhs => rw [diag_eq_ofReal hA v]
        calc
          star b * (((A v v).re : ℂ) * b) = (star b * b) * ((A v v).re : ℂ) := by ring
          _ = ((‖b‖ ^ 2 : ℝ) : ℂ) * ((A v v).re : ℂ) := by rw [star_mul_self_eq_ofReal_norm_sq]
          _ = ((‖b‖ ^ 2 * (A v v).re : ℝ) : ℂ) := by push_cast; rfl
      have hcross : star b * (A v u * a) = star (star a * A u v * b) := by
        rw [hAvu]
        simp [mul_comm, mul_left_comm]
      have hre_eq : (star x ⬝ᵥ A *ᵥ x).re =
          ‖a‖ ^ 2 * (A u u).re + 2 * (star a * A u v * b).re + ‖b‖ ^ 2 * (A v v).re := by
        rw [hdot]
        have hsplit : star a * (A u u * a + A u v * b) + star b * (A v u * a + A v v * b) =
            star a * (A u u * a) + (star a * A u v * b + star b * (A v u * a)) +
              star b * (A v v * b) := by ring
        rw [hsplit, hdiag_u, hdiag_v, hcross]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
        ring
      linarith
    have hu_nn : 0 ≤ (A u u).re := diag_re_nonneg hA u
    have hv_nn : 0 ≤ (A v v).re := diag_re_nonneg hA v
    by_cases hu_pos : 0 < (A u u).re
    · have hq := hquad (-A u v) ((A u u).re : ℂ)
      have hnorm_a : ‖-A u v‖ ^ 2 = ‖A u v‖ ^ 2 := by simp
      have hnorm_b : ‖((A u u).re : ℂ)‖ ^ 2 = (A u u).re ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hmid : (star (-A u v) * A u v * ((A u u).re : ℂ)).re =
          -(‖A u v‖ ^ 2 * (A u u).re) := by
        have h1 : star (-A u v) * A u v * ((A u u).re : ℂ) =
            -((‖A u v‖ ^ 2 * (A u u).re : ℝ) : ℂ) := by
          rw [star_neg, neg_mul, neg_mul, star_mul_self_eq_ofReal_norm_sq]
          push_cast
          rfl
        rw [h1, Complex.neg_re, Complex.ofReal_re]
      rw [hnorm_a, hnorm_b, hmid] at hq
      nlinarith
    · have hu0 : (A u u).re = 0 := le_antisymm (le_of_not_gt hu_pos) hu_nn
      have hq := hquad (-(((A v v).re + 1 : ℝ) : ℂ) * A u v) ((‖A u v‖ ^ 2 : ℝ) : ℂ)
      have hnorm_b : ‖((‖A u v‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = (‖A u v‖ ^ 2) ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hmid :
          (star (-(((A v v).re + 1 : ℝ) : ℂ) * A u v) * A u v * ((‖A u v‖ ^ 2 : ℝ) : ℂ)).re =
          -(((A v v).re + 1) * (‖A u v‖ ^ 2) ^ 2) := by
        have h1 : star (-(((A v v).re + 1 : ℝ) : ℂ) * A u v) * A u v * ((‖A u v‖ ^ 2 : ℝ) : ℂ) =
            -((((A v v).re + 1) * (‖A u v‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
          rw [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
          calc
            star (A u v) * -(((A v v).re + 1 : ℝ) : ℂ) * A u v * ((‖A u v‖ ^ 2 : ℝ) : ℂ)
                = -(((A v v).re + 1 : ℝ) : ℂ) * (star (A u v) * A u v) *
                    ((‖A u v‖ ^ 2 : ℝ) : ℂ) := by ring
            _ = -(((A v v).re + 1 : ℝ) : ℂ) * ((‖A u v‖ ^ 2 : ℝ) : ℂ) *
                    ((‖A u v‖ ^ 2 : ℝ) : ℂ) := by rw [star_mul_self_eq_ofReal_norm_sq]
            _ = -((((A v v).re + 1) * (‖A u v‖ ^ 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.neg_re, Complex.ofReal_re]
      rw [hu0, mul_zero, hnorm_b, hmid] at hq
      have h4 : (‖A u v‖ ^ 2) ^ 2 ≤ 0 := by nlinarith
      have h2 : ‖A u v‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖A u v‖ ^ 2)]
      rw [hu0, zero_mul, h2]

theorem row_eq_zero_of_diag_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {u : ι}
    (hu : A u u = 0) (v : ι) : A u v = 0 := by
  have hle := norm_sq_le_diag_mul_diag hA u v
  rw [hu, Complex.zero_re, zero_mul] at hle
  have h0 : ‖A u v‖ = 0 := by nlinarith [sq_nonneg ‖A u v‖, norm_nonneg (A u v)]
  exact norm_eq_zero.mp h0

theorem permanent_eq_zero_of_diag_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {u : ι}
    (hu : A u u = 0) : A.permanent = 0 :=
  TruthMines.Core.permanent_eq_zero_of_row_zero A u (row_eq_zero_of_diag_eq_zero hA hu)

theorem hadamard_star_permanent_eq_zero_of_diag_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {u : ι} (hu : A u u = 0) : (A ⊙ A.map star).permanent = 0 := by
  refine TruthMines.Core.permanent_eq_zero_of_row_zero _ u fun v => ?_
  simp [Matrix.hadamard_apply, row_eq_zero_of_diag_eq_zero hA hu v]

end PosSemidefBasics

section DiagonalNormalization

theorem diagonalNormalization_diag {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hpos : ∀ u, A u u ≠ 0) (u : ι) :
    diagonalNormalization A u u = 1 := by
  have hre_pos : 0 < (A u u).re := (diag_ne_zero_iff_re_pos hA u).mp (hpos u)
  simp only [diagonalNormalization, Matrix.of_apply]
  have hsq : Real.sqrt (A u u).re * Real.sqrt (A u u).re = (A u u).re :=
    Real.mul_self_sqrt (le_of_lt hre_pos)
  rw [hsq]
  conv_lhs => rw [diag_eq_ofReal hA u]
  exact div_self (by exact_mod_cast hre_pos.ne')

theorem supportGraph_diagonalNormalization {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hpos : ∀ u, A u u ≠ 0) :
    supportGraph (diagonalNormalization A) = supportGraph A := by
  ext u v
  simp only [supportGraph, diagonalNormalization, Matrix.of_apply]
  have hsqrt : ∀ x, Real.sqrt (A x x).re ≠ 0 := fun x =>
    (Real.sqrt_pos.mpr ((diag_ne_zero_iff_re_pos hA x).mp (hpos x))).ne'
  have hden : ∀ x y, ((Real.sqrt (A x x).re * Real.sqrt (A y y).re : ℝ) : ℂ) ≠ 0 := fun x y => by
    exact_mod_cast mul_ne_zero (hsqrt x) (hsqrt y)
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h))⟩
    · exact ⟨hne, Or.inr (left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h))⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (div_ne_zero h (hden u v))⟩
    · exact ⟨hne, Or.inr (div_ne_zero h (hden v u))⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eq_diagonal_mul_diagonalNormalization_mul_diagonal {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hpos : ∀ u, A u u ≠ 0) :
    A = Matrix.diagonal (fun u => (Real.sqrt (A u u).re : ℂ)) *
        diagonalNormalization A *
        Matrix.diagonal (fun u => (Real.sqrt (A u u).re : ℂ)) := by
  ext u v
  have hu_pos : 0 < (A u u).re := (diag_ne_zero_iff_re_pos hA u).mp (hpos u)
  have hv_pos : 0 < (A v v).re := (diag_ne_zero_iff_re_pos hA v).mp (hpos v)
  have hden : ((Real.sqrt (A u u).re * Real.sqrt (A v v).re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_pos.mpr hv_pos)).ne'
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, diagonalNormalization, Matrix.of_apply]
  push_cast
  have hden' : ((Real.sqrt (A u u).re : ℂ) * (Real.sqrt (A v v).re : ℂ)) ≠ 0 := by
    simpa using hden
  field_simp [hden']

theorem diagonalNormalization_eq_conj_mul {A : Matrix ι ι ℂ} :
    diagonalNormalization A =
      (Matrix.diagonal (fun u => ((Real.sqrt (A u u).re)⁻¹ : ℂ)))ᴴ * A *
        Matrix.diagonal (fun u => ((Real.sqrt (A u u).re)⁻¹ : ℂ)) := by
  ext u v
  simp only [diagonalNormalization, Matrix.of_apply, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, Complex.star_def,
    map_inv₀, Complex.conj_ofReal]
  push_cast
  ring

theorem posSemidef_diagonalNormalization {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (diagonalNormalization A).PosSemidef := by
  rw [diagonalNormalization_eq_conj_mul]
  exact hA.conjTranspose_mul_mul_same _

theorem permanent_eq_prod_diag_mul_diagonalNormalization {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hpos : ∀ u, A u u ≠ 0) :
    A.permanent = (∏ u, A u u) * (diagonalNormalization A).permanent := by
  conv_lhs => rw [eq_diagonal_mul_diagonalNormalization_mul_diagonal hA hpos]
  rw [TruthMines.Core.permanent_mul_diagonal, TruthMines.Core.permanent_diagonal_mul]
  have hprod : (∏ u : ι, (Real.sqrt (A u u).re : ℂ)) * (∏ u : ι, (Real.sqrt (A u u).re : ℂ)) =
      ∏ u : ι, A u u := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hu : 0 ≤ (A u u).re := diag_re_nonneg hA u
    conv_rhs => rw [diag_eq_ofReal hA u]
    exact_mod_cast Real.mul_self_sqrt hu
  calc
    (∏ u, (Real.sqrt (A u u).re : ℂ)) * (diagonalNormalization A).permanent *
        (∏ u, (Real.sqrt (A u u).re : ℂ))
        = ((∏ u, (Real.sqrt (A u u).re : ℂ)) * (∏ u, (Real.sqrt (A u u).re : ℂ))) *
            (diagonalNormalization A).permanent := by ring
    _ = (∏ u, A u u) * (diagonalNormalization A).permanent := by rw [hprod]

theorem hadamard_star_permanent_eq_prod_diag_sq_mul_diagonalNormalization {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hpos : ∀ u, A u u ≠ 0) :
    (A ⊙ A.map star).permanent =
      (∏ u, A u u) ^ 2 *
        (diagonalNormalization A ⊙ (diagonalNormalization A).map star).permanent := by
  have hmat : A ⊙ A.map star =
      Matrix.diagonal (fun u => A u u) *
        (diagonalNormalization A ⊙ (diagonalNormalization A).map star) *
        Matrix.diagonal (fun u => A u u) := by
    ext u v
    have hu : 0 < (A u u).re := (diag_ne_zero_iff_re_pos hA u).mp (hpos u)
    have hv : 0 < (A v v).re := (diag_ne_zero_iff_re_pos hA v).mp (hpos v)
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hadamard_star_apply,
      diagonalNormalization, Matrix.of_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
      div_pow, mul_pow, sq_abs, Real.sq_sqrt (le_of_lt hu), Real.sq_sqrt (le_of_lt hv)]
    have hdu : A u u = ((A u u).re : ℂ) := diag_eq_ofReal hA u
    have hdv : A v v = ((A v v).re : ℂ) := diag_eq_ofReal hA v
    have hu' : ((A u u).re : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hv' : ((A v v).re : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    push_cast
    rw [hdu, hdv]
    simp only [Complex.ofReal_re]
    field_simp [hu', hv']
  rw [hmat, TruthMines.Core.permanent_mul_diagonal, TruthMines.Core.permanent_diagonal_mul]
  ring

end DiagonalNormalization

section BipartiteBlockReduction

universe u

/-- A unit-diagonal Hermitian matrix with bipartite off-diagonal support is permutationally
equivalent to a block matrix `bipartiteBlock X = fromBlocks 1 X Xᴴ 1`. -/
theorem exists_bipartiteBlock_reindex {ι : Type u} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hdiag : ∀ u, C u u = 1)
    (hbip : (supportGraph C).IsBipartite) :
    ∃ (α β : Type u) (_ : Fintype α) (_ : DecidableEq α) (_ : Fintype β) (_ : DecidableEq β)
      (e : α ⊕ β ≃ ι) (X : Matrix α β ℂ),
      C.submatrix e e = bipartiteBlock X ∧ (bipartiteBlock X).PosSemidef := by
  obtain ⟨c⟩ := hbip
  let α := {u : ι // c u = 0}
  let β := {u : ι // c u = 1}
  let e : α ⊕ β ≃ ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun u =>
        if h : c u = 0 then Sum.inl ⟨u, h⟩
        else Sum.inr ⟨u, by
          have hlt : (c u).val < 2 := (c u).isLt
          have hne : (c u).val ≠ 0 := fun hv => h (Fin.ext hv)
          exact Fin.ext (by omega)⟩
      left_inv := by
        rintro (⟨u, hu⟩ | ⟨u, hu⟩)
        · simp [hu]
        · have hne : c u ≠ 0 := by rw [hu]; decide
          simp [hne]
      right_inv := by
        intro u
        by_cases h : c u = 0 <;> simp [h] }
  let X : Matrix α β ℂ := Matrix.of fun i j => C i.1 j.1
  have hsub : C.submatrix e e = bipartiteBlock X := by
    ext (i | j) (i' | j')
    · simp only [Matrix.submatrix_apply, bipartiteBlock, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, e, Equiv.coe_fn_mk, Sum.elim_inl]
      by_cases hij : i = i'
      · subst hij; simp [hdiag]
      · simp only [hij, ↓reduceIte]
        have hne : i.1 ≠ i'.1 := fun h => hij (Subtype.ext h)
        by_contra hnz
        have hadj : (supportGraph C).Adj i.1 i'.1 := ⟨hne, Or.inl hnz⟩
        have hcol : c i.1 ≠ c i'.1 := c.valid hadj
        exact hcol (by rw [i.2, i'.2])
    · simp [bipartiteBlock, X, e]
    · have hsym : C j.1 i'.1 = star (C i'.1 j.1) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hC.isHermitian j.1) i'.1).symm
      simp [bipartiteBlock, X, e, Matrix.conjTranspose_apply, hsym]
    · simp only [Matrix.submatrix_apply, bipartiteBlock, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, e, Equiv.coe_fn_mk, Sum.elim_inr]
      by_cases hjj : j = j'
      · subst hjj; simp [hdiag]
      · simp only [hjj, ↓reduceIte]
        have hne : j.1 ≠ j'.1 := fun h => hjj (Subtype.ext h)
        by_contra hnz
        have hadj : (supportGraph C).Adj j.1 j'.1 := ⟨hne, Or.inl hnz⟩
        have hcol : c j.1 ≠ c j'.1 := c.valid hadj
        exact hcol (by rw [j.2, j'.2])
  refine ⟨α, β, inferInstance, inferInstance, inferInstance, inferInstance, e, X, hsub, ?_⟩
  rw [← hsub]
  exact hC.submatrix e

theorem rowWeightSum_nonneg {α β : Type*} [Fintype β] (X : Matrix α β ℂ) (i : α) :
    0 ≤ rowWeightSum X i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rowWeightSqSum_nonneg {α β : Type*} [Fintype β] (X : Matrix α β ℂ) (i : α) :
    0 ≤ rowWeightSqSum X i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem colWeightSum_nonneg {α β : Type*} [Fintype α] (X : Matrix α β ℂ) (j : β) :
    0 ≤ colWeightSum X j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rowWeightSqSum_le_sq {α β : Type*} [Fintype β] (X : Matrix α β ℂ) (i : α) :
    rowWeightSqSum X i ≤ (rowWeightSum X i) ^ 2 := by
  unfold rowWeightSqSum rowWeightSum
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ => sq_nonneg (‖X i k‖)) (Finset.mem_univ j))
    (sq_nonneg _)

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem one_sub_conjTranspose_mul_posSemidef {X : Matrix α β ℂ}
    (hB : (bipartiteBlock X).PosSemidef) :
    (1 - Xᴴ * X).PosSemidef := by
  have hherm : (1 - Xᴴ * X).IsHermitian := by
    change (1 - Xᴴ * X)ᴴ = 1 - Xᴴ * X
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun w => ?_
  let z : α ⊕ β → ℂ := Sum.elim (-(X *ᵥ w)) w
  have hge := hB.dotProduct_mulVec_nonneg z
  have hmv : bipartiteBlock X *ᵥ z = Sum.elim (0 : α → ℂ) ((1 - Xᴴ * X) *ᵥ w) := by
    ext (i | j)
    · simp only [bipartiteBlock, z, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.one_mulVec, neg_add_cancel, Pi.zero_apply]
    · simp only [bipartiteBlock, z, Matrix.fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
  have hdot : star z ⬝ᵥ bipartiteBlock X *ᵥ z = star w ⬝ᵥ (1 - Xᴴ * X) *ᵥ w := by
    rw [hmv]
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    simp [z]
  rwa [hdot] at hge

theorem one_sub_mul_conjTranspose_posSemidef {X : Matrix α β ℂ}
    (hB : (bipartiteBlock X).PosSemidef) :
    (1 - X * Xᴴ).PosSemidef := by
  have hherm : (1 - X * Xᴴ).IsHermitian := by
    change (1 - X * Xᴴ)ᴴ = 1 - X * Xᴴ
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v => ?_
  let z : α ⊕ β → ℂ := Sum.elim v (-(Xᴴ *ᵥ v))
  have hge := hB.dotProduct_mulVec_nonneg z
  have hmv : bipartiteBlock X *ᵥ z = Sum.elim ((1 - X * Xᴴ) *ᵥ v) (0 : β → ℂ) := by
    ext (i | j)
    · simp only [bipartiteBlock, z, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    · simp only [bipartiteBlock, z, Matrix.fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.one_mulVec, add_neg_cancel, Pi.zero_apply]
  have hdot : star z ⬝ᵥ bipartiteBlock X *ᵥ z = star v ⬝ᵥ (1 - X * Xᴴ) *ᵥ v := by
    rw [hmv]
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    simp [z]
  rwa [hdot] at hge

theorem rowWeightSum_le_one {X : Matrix α β ℂ} (hB : (bipartiteBlock X).PosSemidef) (i : α) :
    rowWeightSum X i ≤ 1 := by
  have hdiag := diag_re_nonneg (one_sub_mul_conjTranspose_posSemidef hB) i
  have hentry : (((1 - X * Xᴴ : Matrix α α ℂ) i i)).re = 1 - rowWeightSum X i := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.sub_re, Complex.one_re, Complex.re_sum, rowWeightSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_star_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  linarith

theorem colWeightSum_le_one {X : Matrix α β ℂ} (hB : (bipartiteBlock X).PosSemidef) (j : β) :
    colWeightSum X j ≤ 1 := by
  have hdiag := diag_re_nonneg (one_sub_conjTranspose_mul_posSemidef hB) j
  have hentry : (((1 - Xᴴ * X : Matrix β β ℂ) j j)).re = 1 - colWeightSum X j := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.sub_re, Complex.one_re, Complex.re_sum, colWeightSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  linarith

theorem entryWeight_le_one {X : Matrix α β ℂ} (hB : (bipartiteBlock X).PosSemidef)
    (i : α) (j : β) : ‖X i j‖ ^ 2 ≤ 1 := by
  calc
    ‖X i j‖ ^ 2 ≤ rowWeightSum X i :=
      Finset.single_le_sum (fun k _ => sq_nonneg (‖X i k‖)) (Finset.mem_univ j)
    _ ≤ 1 := rowWeightSum_le_one hB i

end BipartiteBlockReduction

section UnitModulusBlocks

theorem permanent_unitModulusBlock {ω : ℂ} (hω : ‖ω‖ = 1) :
    (unitModulusBlock ω).permanent = 2 := by
  rw [TruthMines.Core.permanent_fin2]
  simp only [unitModulusBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_star_self_eq_ofReal_norm_sq, hω]
  norm_num

theorem hadamard_star_permanent_unitModulusBlock {ω : ℂ} (hω : ‖ω‖ = 1) :
    (unitModulusBlock ω ⊙ (unitModulusBlock ω).map star).permanent = 2 := by
  rw [TruthMines.Core.permanent_fin2]
  simp only [hadamard_star_apply, unitModulusBlock, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_one, norm_star, hω]
  norm_num

theorem permanent_eq_hadamard_star_of_isDirectSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : IsDirectSumOfUnitAndTwoByTwoBlocks C) :
    (C ⊙ C.map star).permanent = C.permanent := by
  obtain ⟨k, ℓ, ω, e, hω, heq⟩ := hC
  have hP : C.permanent = (2 : ℂ) ^ k := by
    rw [← TruthMines.Core.permanent_submatrix_equiv e C, heq,
      TruthMines.Core.permanent_fromBlocks_zero, TruthMines.Core.permanent_blockDiagonal,
      Matrix.permanent_one, mul_one]
    have hprod : ∏ r : Fin k, (unitModulusBlock (ω r)).permanent = ∏ _r : Fin k, (2 : ℂ) :=
      Finset.prod_congr rfl fun r _ => permanent_unitModulusBlock (hω r)
    rw [hprod]
    simp
  have hQ : (C ⊙ C.map star).permanent = (2 : ℂ) ^ k := by
    rw [← TruthMines.Core.permanent_submatrix_equiv e (C ⊙ C.map star), ← hadamard_star_submatrix,
      heq]
    have hblock :
        Matrix.fromBlocks (Matrix.blockDiagonal fun r => unitModulusBlock (ω r)) 0 0
          (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊙
        (Matrix.fromBlocks (Matrix.blockDiagonal fun r => unitModulusBlock (ω r)) 0 0
          (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ)).map star =
        Matrix.fromBlocks
          (Matrix.blockDiagonal fun r => unitModulusBlock (ω r) ⊙ (unitModulusBlock (ω r)).map star)
          0 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) := by
      ext (⟨a, r⟩ | b) (⟨a', r'⟩ | b')
      · by_cases hr : r = r'
        · subst hr
          simp [Matrix.hadamard_apply, Matrix.blockDiagonal_apply]
        · simp [Matrix.hadamard_apply, Matrix.blockDiagonal_apply, hr]
      · simp [Matrix.hadamard_apply]
      · simp [Matrix.hadamard_apply]
      · by_cases hb : b = b'
        · subst hb; simp [Matrix.hadamard_apply]
        · simp [Matrix.hadamard_apply, hb]
    rw [hblock, TruthMines.Core.permanent_fromBlocks_zero, TruthMines.Core.permanent_blockDiagonal,
      Matrix.permanent_one, mul_one]
    have hprod :
        ∏ r : Fin k, (unitModulusBlock (ω r) ⊙ (unitModulusBlock (ω r)).map star).permanent =
          ∏ _r : Fin k, (2 : ℂ) :=
      Finset.prod_congr rfl fun r _ => hadamard_star_permanent_unitModulusBlock (hω r)
    rw [hprod]
    simp
  rw [hP, hQ]

end UnitModulusBlocks

end TruthMines.CholletBipartiteCorrelations
