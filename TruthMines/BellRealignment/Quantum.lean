import TruthMines.BellRealignment.Tomography

/-!
# Quantum score

The mixed coefficients of the observed table are the entries of the
realignment matrix times a fixed scalar. Its mean costs only four times
that scalar per unit of trace.
-/
noncomputable section
namespace TruthMines.BellRealignment
open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker

variable {A B : Type} [Fintype A] [Fintype B]

/-- Row and column indices collect the entries on one party each. -/
def realign (ρ : Bipartite A B) (i : A × A) (j : B × B) : ℂ :=
  ρ (i.1, j.1) (i.2, j.2)

/-- Dual pairing, with conjugation absorbed into the witness. -/
def score (ρ : Bipartite A B) (W : Witness A B) :=
  ∑ i, ∑ j, W i j * realign ρ i j

variable [DecidableEq A] [DecidableEq B]

lemma weighted_table {ρ : Bipartite A B} (hρ : ρ.PosSemidef)
    (u : Question A → ℂ) (v : Question B → ℂ) :
    (𝔼 q, 𝔼 r, (u q * v r) * (table ρ probe probe q r : ℂ)) =
    ∑ a, ∑ b, ∑ a', ∑ b', ρ (a,b) (a',b') *
      ((𝔼 q, u q * probe q a' a) * (𝔼 r, v r * probe r b' b)) := by
  simp only [table_complex hρ (probe_psd _) (probe_psd _), trace, diag_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
  rw [Fintype.expect_mul_expect, mul_expect]
  refine expect_congr rfl fun q _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun r _ => ?_
  ring

lemma mixed_table {ρ : Bipartite A B} (hρ : ρ.PosSemidef)
    (i : A × A) (j : B × B) :
    mixed (table ρ probe probe) i j =
      ((weight A * weight B : ℝ) : ℂ) * realign ρ i j := by
  unfold mixed
  rw [weighted_table hρ (fun q => chi q i) (fun r => chi r j)]
  simp [entry_probe, Prod.ext_iff, ite_and, realign, mul_comm]

lemma mean_table {ρ : Bipartite A B} (hρ : ρ.PosSemidef) :
    (𝔼 q, 𝔼 r, table ρ probe probe q r) = (weight A * weight B) * (4 * ρ.trace.re) := by
  have he : (((𝔼 q, 𝔼 r, table ρ probe probe q r) : ℝ) : ℂ) =
      ((weight A * weight B : ℝ) : ℂ) * (4 * ρ.trace) := by
    have h := weighted_table hρ (fun _ => 1) (fun _ => 1)
    simp only [one_mul, mean_probe, mul_ite, mul_zero, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true] at h
    rw [Complex.ofReal_expect]
    simp_rw [Complex.ofReal_expect]
    rw [h, trace, Fintype.sum_prod_type]
    simp only [mul_sum, diag_apply, Complex.ofReal_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simpa using congrArg Complex.re he

theorem quantum {ρ : Bipartite A B} (hρ : ρ.PosSemidef) (W : Witness A B) (t : ℝ) :
    value (bell W t) (table ρ probe probe) =
      (weight A * weight B) * ((score ρ W).re - 4 * t^4 * ρ.trace.re) := by
  rw [bell_value, mean_table hρ]
  have h : (∑ i, ∑ j, W i j * mixed (table ρ probe probe) i j) =
      ((weight A * weight B : ℝ) : ℂ) * score ρ W := by
    simp only [mixed_table hρ, score, mul_sum, mul_left_comm]
  rw [h, Complex.re_ofReal_mul]
  ring

end TruthMines.BellRealignment
