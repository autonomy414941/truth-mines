import TruthMines.Frontier
import TruthMines.QuadraticKreissPowerBounds.Main

/-!
# Named Questions and Frontier for the Sharp Quadratic Kreiss Power Bound

This module registers for `#frontier` our Lean 4 formalization of the main theorems from
`experiments/quadratic-kreiss-power-bounds/README.md`:

* `SharpQuadraticKreissEuclideanEnvelope` (**proved**): for every `1 ≤ K`, the two-dimensional
  Euclidean fixed-`K` Kreiss power envelope is `P_2(2, K) = 2(K + √(K^2 - 1))`, attained at the
  first power by the square-zero operator `squareZeroOp (sharpKreissBound K)`; every
  finite-Kreiss-constant operator on `EuclideanSpace ℂ (Fin 2)` satisfies `M(A) / 𝒦(A) < 4`,
  and the sharp Euclidean Kreiss multiplier is `C_2(2) = 4`.
* `SharpQuadraticKreissHilbertOperators` (**proved**): on any complex Hilbert space `H`, every
  operator `A` with `IsKreissBounded A K` (`1 ≤ K`) satisfies the first-power bound
  `‖A‖ ≤ 2(K + √(K^2 - 1))`, and if `A` is annihilated by a quadratic polynomial then
  `‖A ^ k‖ ≤ 2(K + √(K^2 - 1))` for all `k : ℕ`.
* `QuadraticKreissArbitraryNormBound` (**proved**): on any complex Banach space `E`, every
  operator `A` with `IsKreissBounded A K` (`1 ≤ K`) satisfies `‖A‖ ≤ 4 * K`, and if `A` is
  annihilated by a quadratic polynomial then `‖A ^ k‖ ≤ (128599 / 25920) * K` for all `k : ℕ`;
  in particular every finite-Kreiss-constant operator on any two-dimensional complex normed space
  satisfies `M(A) / 𝒦(A) ≤ 128599 / 25920 < 5 < 2 * Real.exp 1`.

Note: `FirstPower.lean` and `Main.lean` prove the Hilbert-space and Banach-space theorems
universe-polymorphically over `Type u`; the frontier propositions below instantiate `Type 0` so
that each proposition lives in `Prop` with no universe parameters.
-/

set_option autoImplicit false

open scoped ENNReal

namespace TruthMines.QuadraticKreissPowerBounds

/-! ## Settled questions -/

/-- **Sharp Two-Dimensional Euclidean Kreiss Power Envelope and Multiplier**:
for every `1 ≤ K`, `P_2(2, K) = 2 * (K + √(K ^ 2 - 1))`, attained at the first power by the
square-zero operator `squareZeroOp (sharpKreissBound K)`; consequently `C_2(2) = 4`, with strict
inequality `M(A) / 𝒦(A) < 4` for every finite-Kreiss-constant `2 × 2` Euclidean operator. -/
@[open_question, search_keys "Kreiss constant" "power bounded" "sharp Kreiss bound" "Chalmoukis-Tsikalas-Yakubovich" "LeVeque-Trefethen" "Spijker"]
def SharpQuadraticKreissEuclideanEnvelope : Prop :=
  (∀ K : ℝ, 1 ≤ K →
    euclideanFixedKEnvelope K = ENNReal.ofReal (sharpKreissBound K) ∧
    kreissConstant (squareZeroOp (sharpKreissBound K : ℂ)) ≤ ENNReal.ofReal K ∧
    ‖squareZeroOp (sharpKreissBound K : ℂ)‖ = sharpKreissBound K ∧
    powerSup (squareZeroOp (sharpKreissBound K : ℂ)) = ENNReal.ofReal (sharpKreissBound K)) ∧
  euclideanKreissMultiplier = 4 ∧
  (∀ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
    kreissConstant A ≠ ⊤ → powerSup A / kreissConstant A < 4)

/-- Proof of `SharpQuadraticKreissEuclideanEnvelope`. -/
theorem sharpQuadraticKreissEuclideanEnvelope_proved :
    SharpQuadraticKreissEuclideanEnvelope := by
  refine ⟨fun K hK1 => ?_, euclideanKreissMultiplier_eq_four, powerSup_div_kreissConstant_lt_four⟩
  have hP2 : 2 ≤ sharpKreissBound K := two_le_sharpKreissBound hK1
  have hP0 : 0 ≤ sharpKreissBound K := by linarith
  refine ⟨euclideanFixedKEnvelope_eq hK1,
    (kreissConstant_squareZeroOp_le_iff hP0 hK1).mpr le_rfl, ?_, ?_⟩
  · rw [norm_squareZeroOp, Complex.norm_real, Real.norm_of_nonneg hP0]
  · rw [powerSup_squareZeroOp hP0, max_eq_right (by linarith)]

/-- **Sharp Quadratic Kreiss Power Bound in Arbitrary Hilbert Dimension**:
on any complex Hilbert space `H`, every operator `A` satisfying the discrete-time Kreiss condition
with constant `K ≥ 1` has `‖A‖ ≤ 2 * (K + √(K ^ 2 - 1))`, and if `A` is annihilated by a quadratic
polynomial then `‖A ^ k‖ ≤ 2 * (K + √(K ^ 2 - 1))` for all `k : ℕ`. -/
@[open_question, search_keys "Kreiss constant" "quadratic operator" "Hilbert space" "power norm" "sharp Kreiss bound"]
def SharpQuadraticKreissHilbertOperators : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (K : ℝ),
    1 ≤ K → IsKreissBounded A K →
    ‖A‖ ≤ sharpKreissBound K ∧
    (IsAnnihilatedByQuadratic A → ∀ k : ℕ, ‖A ^ k‖ ≤ sharpKreissBound K)

/-- Proof of `SharpQuadraticKreissHilbertOperators`. -/
theorem sharpQuadraticKreissHilbertOperators_proved :
    SharpQuadraticKreissHilbertOperators := by
  intro H _ _ _ A K hK1 hA
  exact ⟨norm_le_sharpKreissBound_of_hilbert hK1 hA,
    fun hquad k => norm_pow_le_sharpKreissBound_hilbert_quadratic hquad hK1 hA k⟩

/-- **Quadratic Kreiss Power Bound in Arbitrary Complex Induced Norms**:
on any complex Banach space `E`, every operator `A` satisfying the discrete-time Kreiss condition
with constant `K ≥ 1` has `‖A‖ ≤ 4 * K`, and if `A` is annihilated by a quadratic polynomial then
`‖A ^ k‖ ≤ (128599 / 25920) * K` for all `k : ℕ`. In particular, on every two-dimensional complex
normed space `E`, every finite-Kreiss-constant operator satisfies
`M(A) / 𝒦(A) ≤ 128599 / 25920 < 5 < 2 * Real.exp 1`. -/
@[open_question, search_keys "Kreiss constant" "Banach space" "induced norm" "Spijker" "quadratic operator" "LeVeque-Trefethen"]
def QuadraticKreissArbitraryNormBound : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (K : ℝ),
    1 ≤ K → IsKreissBounded A K →
    ‖A‖ ≤ 4 * K ∧
    (IsAnnihilatedByQuadratic A → ∀ k : ℕ, ‖A ^ k‖ ≤ (128599 / 25920 : ℝ) * K)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
    Module.finrank ℂ E = 2 →
    ∀ A : E →L[ℂ] E, kreissConstant A ≠ ⊤ →
      powerSup A / kreissConstant A ≤ ENNReal.ofReal (128599 / 25920)) ∧
  ((128599 : ℝ) / 25920 < 5 ∧ (5 : ℝ) < 2 * Real.exp 1)

/-- Proof of `QuadraticKreissArbitraryNormBound`. -/
theorem quadraticKreissArbitraryNormBound_proved :
    QuadraticKreissArbitraryNormBound := by
  refine ⟨?_, ?_, banach_const_lt_five, five_lt_two_mul_exp_one⟩
  · intro E _ _ _ A K hK1 hA
    exact ⟨norm_le_four_mul_of_banach hK1 hA,
      fun hquad k => norm_pow_le_banach_quadratic hquad hK1 hA k⟩
  · intro E _ _ _ hdim A hfin
    exact powerSup_div_kreissConstant_le_arbitrary_norm_dim2 hdim A hfin

end TruthMines.QuadraticKreissPowerBounds
