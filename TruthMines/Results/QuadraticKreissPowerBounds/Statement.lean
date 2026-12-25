module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.Core.OperatorTheory.Kreiss

/-!
# Statements for the Sharp Quadratic Kreiss Power Bound

Defines the fixed-`K` Kreiss bound `sharpKreissBound`, the two-dimensional Euclidean fixed-`K`
Kreiss power envelope `euclideanFixedKEnvelope`, the Euclidean Kreiss multiplier
`euclideanKreissMultiplier`, and the concrete `2 × 2` upper-triangular and square-zero operators
`upperTriOp` and `squareZeroOp` on `EuclideanSpace ℂ (Fin 2)`, together with the three settled
headline claims:

* `Claim.sharpQuadraticKreissEuclideanEnvelope`: exact two-dimensional Euclidean envelope
  `P_2(2, K) = 2 (K + √(K^2 - 1))` attained by `squareZeroOp (sharpKreissBound K)`, strict
  inequality `M(A) / 𝒦(A) < 4`, and exact multiplier `C_2(2) = 4`.
* `Claim.sharpQuadraticKreissHilbertOperators`: universe-polymorphic sharp Hilbert-space first-power
  and quadratic-operator power bound `‖A ^ k‖ ≤ 2 (K + √(K^2 - 1))`.
* `Claim.quadraticKreissArbitraryNormBound`: universe-polymorphic Banach-space first-power bound
  `‖A‖ ≤ 4 K` and quadratic-operator bound `‖A ^ k‖ ≤ (128599 / 25920) K`, with the 2D induced-norm
  consequence `M(A) / 𝒦(A) ≤ 128599 / 25920 < 5 < 2 e`.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal

namespace TruthMines.Results.QuadraticKreissPowerBounds

export TruthMines.Core.OperatorTheory.Kreiss
  (IsKreissBounded kreissConstant powerSup IsAnnihilatedByQuadratic)

/-- The sharp fixed-`K` Kreiss power bound `2(K + √(K^2 - 1))`. -/
noncomputable def sharpKreissBound (K : ℝ) : ℝ :=
  2 * (K + Real.sqrt (K ^ 2 - 1))

/-- The fixed-`K` two-dimensional Euclidean Kreiss power envelope `P_2(2, K)`. -/
noncomputable def euclideanFixedKEnvelope (K : ℝ) : ℝ≥0∞ :=
  ⨆ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (_ : kreissConstant A ≤ ENNReal.ofReal K), powerSup A

/-- The two-dimensional Euclidean Kreiss multiplier `C_2(2) = sup_{𝒦(A) < ∞} M(A) / 𝒦(A)`. -/
noncomputable def euclideanKreissMultiplier : ℝ≥0∞ :=
  ⨆ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (_ : kreissConstant A ≠ ⊤), powerSup A / kreissConstant A

/-- The `2 × 2` upper-triangular bounded linear operator on `EuclideanSpace ℂ (Fin 2)` sending
`(x₀, x₁)` to `(u * x₀ + v * x₁, w * x₁)`. -/
noncomputable def upperTriOp (u v w : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 ![u * x 0 + v * x 1, w * x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun α x => by
        ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring }
    (‖u‖ + ‖v‖ + ‖w‖)
    (fun x => by
      have hsq_x : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hx0 : ‖x 0‖ ≤ ‖x‖ := by nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg x]
      have hx1 : ‖x 1‖ ≤ ‖x‖ := by nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg x]
      have h0 : ‖u * x 0 + v * x 1‖ ≤ (‖u‖ + ‖v‖) * ‖x‖ := by
        calc ‖u * x 0 + v * x 1‖ ≤ ‖u * x 0‖ + ‖v * x 1‖ := norm_add_le _ _
          _ = ‖u‖ * ‖x 0‖ + ‖v‖ * ‖x 1‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖u‖ * ‖x‖ + ‖v‖ * ‖x‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hx0 (norm_nonneg u))
                (mul_le_mul_of_nonneg_left hx1 (norm_nonneg v))
          _ = (‖u‖ + ‖v‖) * ‖x‖ := by ring
      have h1 : ‖w * x 1‖ ≤ ‖w‖ * ‖x‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx1 (norm_nonneg w)
      have hsq :
          ‖(WithLp.toLp 2 ![u * x 0 + v * x 1, w * x 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
            ((‖u‖ + ‖v‖ + ‖w‖) * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖u * x 0 + v * x 1‖ ^ 2 + ‖w * x 1‖ ^ 2 ≤ ((‖u‖ + ‖v‖ + ‖w‖) * ‖x‖) ^ 2
        have hsum : ‖u * x 0 + v * x 1‖ + ‖w * x 1‖ ≤ (‖u‖ + ‖v‖ + ‖w‖) * ‖x‖ := by linarith
        nlinarith [norm_nonneg (u * x 0 + v * x 1), norm_nonneg (w * x 1),
          mul_nonneg (by positivity : 0 ≤ ‖u‖ + ‖v‖ + ‖w‖) (norm_nonneg x)]
      have hnonneg : 0 ≤ (‖u‖ + ‖v‖ + ‖w‖) * ‖x‖ := by positivity
      change ‖(WithLp.toLp 2 ![u * x 0 + v * x 1, w * x 1] : EuclideanSpace ℂ (Fin 2))‖ ≤
        (‖u‖ + ‖v‖ + ‖w‖) * ‖x‖
      nlinarith [norm_nonneg (WithLp.toLp 2 ![u * x 0 + v * x 1, w * x 1] :
        EuclideanSpace ℂ (Fin 2))])

/-- The `2 × 2` square-zero upper-triangular operator `[[0, b], [0, 0]]`. -/
noncomputable def squareZeroOp (b : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  upperTriOp 0 b 0

/-- **Sharp Two-Dimensional Euclidean Kreiss Power Envelope and Multiplier**:
for every `1 ≤ K`, `P_2(2, K) = 2 * (K + √(K ^ 2 - 1))`, attained at the first power by the
square-zero operator `squareZeroOp (sharpKreissBound K)`; consequently `C_2(2) = 4`, with strict
inequality `M(A) / 𝒦(A) < 4` for every finite-Kreiss-constant `2 × 2` Euclidean operator. -/
def Claim.sharpQuadraticKreissEuclideanEnvelope : Prop :=
  (∀ K : ℝ, 1 ≤ K →
    euclideanFixedKEnvelope K = ENNReal.ofReal (sharpKreissBound K) ∧
    kreissConstant (squareZeroOp (sharpKreissBound K : ℂ)) ≤ ENNReal.ofReal K ∧
    ‖squareZeroOp (sharpKreissBound K : ℂ)‖ = sharpKreissBound K ∧
    powerSup (squareZeroOp (sharpKreissBound K : ℂ)) = ENNReal.ofReal (sharpKreissBound K)) ∧
  euclideanKreissMultiplier = 4 ∧
  (∀ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
    kreissConstant A ≠ ⊤ → powerSup A / kreissConstant A < 4)

/-- **Sharp Quadratic Kreiss Power Bound in Arbitrary Hilbert Dimension**:
on any complex Hilbert space `H : Type u`, every operator `A` satisfying the discrete-time Kreiss
condition with constant `K ≥ 1` has `‖A‖ ≤ 2 * (K + √(K ^ 2 - 1))`, and if `A` is annihilated by a
quadratic polynomial then `‖A ^ k‖ ≤ 2 * (K + √(K ^ 2 - 1))` for all `k : ℕ`. -/
def Claim.sharpQuadraticKreissHilbertOperators.{u} : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (K : ℝ),
    1 ≤ K → IsKreissBounded A K →
    ‖A‖ ≤ sharpKreissBound K ∧
    (IsAnnihilatedByQuadratic A → ∀ k : ℕ, ‖A ^ k‖ ≤ sharpKreissBound K)

/-- **Quadratic Kreiss Power Bound in Arbitrary Complex Induced Norms**:
on any complex Banach space `E : Type u`, every operator `A` satisfying the discrete-time Kreiss
condition with constant `K ≥ 1` has `‖A‖ ≤ 4 * K`, and if `A` is annihilated by a quadratic
polynomial then `‖A ^ k‖ ≤ (128599 / 25920) * K` for all `k : ℕ`. In particular, on every
two-dimensional complex normed space `E : Type u`, every finite-Kreiss-constant operator satisfies
`M(A) / 𝒦(A) ≤ 128599 / 25920 < 5 < 2 * Real.exp 1`. -/
def Claim.quadraticKreissArbitraryNormBound.{u} : Prop :=
  (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (K : ℝ),
    1 ≤ K → IsKreissBounded A K →
    ‖A‖ ≤ 4 * K ∧
    (IsAnnihilatedByQuadratic A → ∀ k : ℕ, ‖A ^ k‖ ≤ (128599 / 25920 : ℝ) * K)) ∧
  (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
    Module.finrank ℂ E = 2 →
    ∀ A : E →L[ℂ] E, kreissConstant A ≠ ⊤ →
      powerSup A / kreissConstant A ≤ ENNReal.ofReal (128599 / 25920)) ∧
  ((128599 : ℝ) / 25920 < 5 ∧ (5 : ℝ) < 2 * Real.exp 1)

end TruthMines.Results.QuadraticKreissPowerBounds
