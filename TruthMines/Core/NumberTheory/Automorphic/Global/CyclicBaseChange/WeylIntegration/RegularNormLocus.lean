/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.PolynomialNullLocus
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.FieldTheory.Separable

/-!
# Regularity of the cyclic norm outside a polynomial null locus

The cyclic norm is polynomial in coordinates over the fixed field.
The exceptional locus is cut out by the resultant of its characteristic
polynomial and its derivative. This resultant is genuinely nonzero.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial MeasureTheory Set Module
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero E]
variable {m n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) E
local notation "P" => MvPolynomial (Fin m) E

/-- Ordered polynomial norm, also defined on singular matrices. -/
private def matrixNorm (σ : Gal(E/F)) : ℕ → M → M
  | 0, _ => 1
  | k+1, X => matrixNorm σ k X * X.map (σ^k).toRingHom

omit [CharZero E] in
private theorem matrixNorm_units (σ : Gal(E/F)) (k : ℕ) (g : GeneralLinearGroup (Fin n) E) :
    matrixNorm σ k g.val = (twistedNorm (glCoefficients n σ) k g).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [matrixNorm,twistedNorm,Units.val_mul,ih,← map_pow]
    rfl

/-- Symbolic coefficients of the conjugated matrix in fixed-field coordinates. -/
private def symbolicCoefficient (b : Basis (Fin m) F M) (σ : Gal(E/F)) :
    Matrix (Fin n) (Fin n) P :=
  fun i j => ∑ l, MvPolynomial.C (σ (b l i j)) * MvPolynomial.X l

omit [CharZero E] in
private theorem eval_symbolicCoefficient (b : Basis (Fin m) F M) (σ : Gal(E/F)) (A : M) :
    (symbolicCoefficient b σ).map (MvPolynomial.eval (fun l => algebraMap F E (b.repr A l))) =
      A.map σ.toRingHom := by
  ext i j
  have h := congrArg (fun B : M => B i j) (b.sum_repr A)
  change (∑ l, b.repr A l • b l) i j = A i j at h
  simp only [Matrix.sum_apply,Matrix.smul_apply] at h
  simp only [Matrix.map_apply,symbolicCoefficient,map_sum,map_mul,MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  rw [← h,map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  change σ (b l i j) * algebraMap F E (b.repr A l) = σ (b.repr A l • (b l i j))
  rw [Algebra.smul_def,map_mul,σ.commutes,mul_comm]

private def symbolicNorm (b : Basis (Fin m) F M) (σ : Gal(E/F)) : ℕ →
    Matrix (Fin n) (Fin n) P
  | 0 => 1
  | k+1 => symbolicNorm b σ k * symbolicCoefficient b (σ^k)

omit [CharZero E] in
private theorem eval_symbolicNorm (b : Basis (Fin m) F M) (σ : Gal(E/F)) (k : ℕ) (A : M) :
    (symbolicNorm b σ k).map (MvPolynomial.eval (fun l => algebraMap F E (b.repr A l))) =
      matrixNorm σ k A := by
  induction k with
  | zero => simp [symbolicNorm,matrixNorm]
  | succ k ih =>
    rw [symbolicNorm,matrixNorm,Matrix.map_mul,ih,eval_symbolicCoefficient]

/-- Fixed-degree resultant defining the nonregular locus. -/
private def normResultant (b : Basis (Fin m) F M) (σ : Gal(E/F)) (k : ℕ) : P :=
  let f := (symbolicNorm b σ k).charpoly
  Polynomial.resultant f f.derivative n (n-1)

private theorem eval_normResultant (b : Basis (Fin m) F M) (σ : Gal(E/F)) (k : ℕ) (A : M) :
    MvPolynomial.eval (fun l => algebraMap F E (b.repr A l)) (normResultant b σ k) =
      Polynomial.resultant (matrixNorm σ k A).charpoly (matrixNorm σ k A).charpoly.derivative := by
  rw [normResultant,← Polynomial.resultant_map_map,← Polynomial.derivative_map,← Matrix.charpoly_map,
    eval_symbolicNorm]
  simp only [Matrix.charpoly_natDegree_eq_dim,Polynomial.natDegree_derivative,Fintype.card_fin]

private theorem resultant_charpoly_ne_zero_iff (A : M) :
    Polynomial.resultant A.charpoly A.charpoly.derivative ≠ 0 ↔ A.charpoly.Separable := by
  rw [ne_eq,Polynomial.resultant_eq_zero_iff]
  simp [A.charpoly_monic.ne_zero,Polynomial.separable_def]

omit [CharZero E] in
private theorem matrixNorm_diagonalNat (σ : Gal(E/F)) (k : ℕ) :
    matrixNorm (n:=n) σ k (diagonal (fun i => ((i.val+1 : ℕ) : E))) =
      diagonal (fun i => (((i.val+1 : ℕ)^k : ℕ) : E)) := by
  induction k with
  | zero => simp [matrixNorm,Matrix.diagonal_one]
  | succ k ih =>
    rw [matrixNorm,ih,Matrix.diagonal_map (map_zero (σ^k).toRingHom),Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change ((↑((i.val+1)^k) : E) * (σ^k) ((i.val+1 : ℕ) : E)) = _
    rw [map_natCast, pow_succ, Nat.cast_mul]

private theorem normResultant_ne_zero (b : Basis (Fin m) F M) (σ : Gal(E/F))
    {k : ℕ} (hk : k ≠ 0) : normResultant b σ k ≠ 0 := by
  intro h
  let A : M := diagonal fun i => ((i.val+1 : ℕ) : E)
  have he := eval_normResultant b σ k A
  rw [h,map_zero] at he
  apply (resultant_charpoly_ne_zero_iff _).mpr _ he.symm
  rw [show A = diagonal (fun i => ((i.val+1 : ℕ) : E)) from rfl,matrixNorm_diagonalNat,
    Matrix.charpoly_diagonal,Polynomial.separable_prod_X_sub_C_iff]
  intro i j hij
  apply Fin.ext
  have hp := Nat.cast_injective (R:=E) hij
  exact Nat.add_right_cancel ((pow_left_injective hk) hp)

/-- In every base-field basis the singular norm discriminant is the
zero set of an actual nonzero coordinate polynomial. -/
theorem cyclicNorm_exceptional_polynomial (b : Basis (Fin m) F M) (σ : Gal(E/F))
    [FiniteDimensional F E] :
    ∃ p : P, p ≠ 0 ∧ ∀ g : GeneralLinearGroup (Fin n) E,
      (MvPolynomial.eval (fun l => algebraMap F E (b.repr g.val l)) p = 0 ↔
        ¬ (cyclicNorm σ n g).val.charpoly.Separable) := by
  refine ⟨normResultant b σ (orderOf σ),normResultant_ne_zero b σ (orderOf_pos σ).ne',?_⟩
  intro g
  rw [eval_normResultant,matrixNorm_units]
  simpa only [not_ne_iff,cyclicNorm] using not_congr (resultant_charpoly_ne_zero_iff (cyclicNorm σ n g).val)

/-- The norm-regular locus of the native invertible matrices is conull
in additive base-field coordinates. -/
theorem ae_cyclicNorm_regular_coordinates
    [FiniteDimensional F E] [TopologicalSpace F] [TopologicalSpace E]
    [IsTopologicalRing E] [T2Space E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (μ : Measure F) [SigmaFinite μ] [NullSingletonClass μ]
    (hcont : Continuous (algebraMap F E)) (b : Basis (Fin m) F M) (σ : Gal(E/F)) :
    ∀ᵐ x : Fin m → F ∂Measure.pi (fun _ => μ),
      ∀ g : GeneralLinearGroup (Fin n) E, (fun l => b.repr g.val l) = x →
        (cyclicNorm σ n g).val.charpoly.Separable := by
  obtain ⟨p,hp,hp'⟩ := cyclicNorm_exceptional_polynomial b σ
  have hae : ∀ᵐ x : Fin m → F ∂Measure.pi (fun _ => μ),
      MvPolynomial.eval (fun l => algebraMap F E (x l)) p ≠ 0 := by
    rw [ae_iff]
    simpa using measure_zero_mvPolynomial_base μ hcont m p hp
  filter_upwards [hae] with x hx g hg
  by_contra hn
  apply hx
  rw [← hg]
  exact (hp' g).mpr hn

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
