module

public import TruthMines.Results.Depolarizing.Defect

@[expose] public section

/-!
# Exponential block lengths for the depolarizing quadratic criterion

Consider independent qubit Pauli errors of total probability `e`, with each
of X, Y, Z occurring with probability `e/3`. Goel, *A Universal Quadratic
Criterion and Three-Use Witness Prove Positive Depolarizing Capacity and
Dimension-Free Distillation* (2026), Section 2, equation (1), proposes a
characterization of zero quantum capacity by symmetrized Schwarz inequalities
on all tensor powers. The location of the zero-capacity threshold is Open
Question 9.1 of that preprint.

Here we prove a lower bound on the length of any strict violation of (1).
For every integer `m ≥ 100`, if the distance below the cloning point `1/4`
is at most `10⁻²⁵ / m²`, the inequality holds on **every** block of length
at most `2^m`, for **every** complex matrix. Thus a quadratic witness would
require exponentially many qubits in the inverse square root of the gap.

The proof is unconditional. No coding theorem or capacity transfer is used.
The bound concerns witnesses of (1). It does not assert zero capacity on a
fixed interval below the cloning point, or a length bound for arbitrary
positive coherent information.

Reference: <https://hexagonmath.org/pdf/2612.01781v1>
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators
open Matrix
open scoped ComplexOrder Matrix

private theorem window_of_error {m : ℕ} (hm : 100 ≤ m) {e : ℝ} (he : e ≤ 1/4)
    (hl : 1/4 - 1/(10^25 * (m:ℝ)^2) ≤ e) :
    Window m (1/(100000000*m)) (1-4*e/3)⁻¹ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht : 2/3 ≤ 1-4*e/3 := by linarith
  have ht' : 0 < 1-4*e/3 := by linarith
  have hw : (1/(100000000*(m:ℝ)))^2 / 100000000 =
      10 * (1/(10^25*(m:ℝ)^2)) := by field_simp; ring
  refine ⟨⟨hm, by field_simp⟩, ?_, ?_⟩
  · rw [hw, ← one_div (1-4*e/3), le_div_iff₀ ht']
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1/(10^25*(m:ℝ)^2)),
      (by positivity : 0 ≤ 1/(10^25*(m:ℝ)^2))]
  · rw [inv_le_iff_one_le_mul₀ ht']
    linarith

/-- All symmetrized Schwarz inequalities through length `2^m`, up to the
cloning threshold from below. The operator difference is positive
semidefinite on the entire input Hilbert space. -/
theorem depolarizing_schwarz_proof {m n : ℕ} (hm : 100 ≤ m) (hn : n ≤ 2^m)
    {e : ℝ} (he : e ≤ 1/4) (hl : 1/4 - 1/(10^25 * (m:ℝ)^2) ≤ e)
    (Z : Block (Fin n)) :
    (dep (Fin n) e (Z * Zᴴ + Zᴴ * Z) -
      (2:ℂ) • (dep (Fin n) e Z * (dep (Fin n) e Z)ᴴ)).PosSemidef := by
  have hp : 0 < 1-4*e/3 := by linarith
  exact defect_psd (window_of_error hm he hl) (inv_mul_cancel₀ hp.ne')
    (by simpa only [Fintype.card_fin]) Z

end TruthMines.Results.Depolarizing
