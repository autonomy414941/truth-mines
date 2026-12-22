module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# A bounded-orbit lemma for symmetric operators

The pointwise boundedness of forward iterates is sufficient. Neither continuity
nor a norm bound for the operator is an assumption. This is the growth argument
in Osterwalder–Schrader quantization.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- A bounded, nonnegative, log-convex sequence cannot increase from index zero. -/
theorem bounded_logConvex_first_le (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hl : ∀ n, a (n+1) ^ 2 ≤ a n * a (n+2)) (B : ℝ) (hb : ∀ n, a n ≤ B) :
    a 1 ≤ a 0 := by
  by_contra! h
  have h0 : 0 < a 0 := by
    by_contra! bad
    have hz : a 0 = 0 := le_antisymm bad (ha 0)
    have hh := hl 0
    norm_num [hz] at hh
    nlinarith [ha 1]
  let r := a 1 / a 0
  have hr : 1 < r := by
    dsimp [r]
    exact (one_lt_div h0).mpr h
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hi : ∀ n, 0 < a n ∧ r * a n ≤ a (n+1) := by
    intro n
    induction n with
    | zero =>
      exact ⟨h0, le_of_eq (div_mul_cancel₀ _ h0.ne')⟩
    | succ n ih =>
      have hp : 0 < a (n+1) := lt_of_lt_of_le (mul_pos hr0 ih.1) ih.2
      refine ⟨hp, (le_of_mul_le_mul_left ?_ ih.1)⟩
      calc
        a n * (r * a (n+1)) = (r * a n) * a (n+1) := by ring
        _ ≤ a (n+1) * a (n+1) := mul_le_mul_of_nonneg_right ih.2 hp.le
        _ ≤ a n * a (n+2) := by simpa only [sq] using hl n
  have hg : ∀ n, r ^ n * a 0 ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        r ^ (n+1) * a 0 = r * (r ^ n * a 0) := by ring
        _ ≤ r * a n := mul_le_mul_of_nonneg_left ih hr0.le
        _ ≤ a (n+1) := (hi n).2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / a 0) hr
  exact (not_lt_of_ge ((hg n).trans (hb n))) ((div_lt_iff₀ h0).mp hn)

/-- A single bounded forward orbit of a symmetric operator controls its initial step;
no information about other vectors is required. -/
theorem norm_apply_le_of_symmetric_bounded_orbit {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (x : E)
    (hbounded : ∃ B : ℝ, ∀ n : ℕ, ‖T^[n] x‖ ≤ B) : ‖T x‖ ≤ ‖x‖ := by
  obtain ⟨B, hB⟩ := hbounded
  change ‖T^[1] x‖ ≤ ‖T^[0] x‖
  apply bounded_logConvex_first_le (fun n => ‖T^[n] x‖) (fun _ => norm_nonneg _) _ B hB
  intro n
  have hn (k : ℕ) : T^[k+1] x = T (T^[k] x) := Function.iterate_succ_apply' T k x
  have heq : inner ℂ (T^[n+1] x) (T^[n+1] x) =
      inner ℂ (T^[n] x) (T^[n+2] x) := by
    rw [hn n, hT, hn (n+1), hn n]
  calc
    ‖T^[n+1] x‖ ^ 2 = ‖inner ℂ (T^[n+1] x) (T^[n+1] x)‖ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_num
    _ = ‖inner ℂ (T^[n] x) (T^[n+2] x)‖ := congrArg norm heq
    _ ≤ _ := norm_inner_le_norm _ _

/-- The elementary bounded-orbit criterion, valid even on a nonseparated pre-Hilbert
space. In particular null vectors are mapped to null vectors. -/
theorem norm_apply_le_of_symmetric_bounded_orbits {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hbounded : ∀ x : E, ∃ B : ℝ, ∀ n : ℕ, ‖T^[n] x‖ ≤ B) (x : E) :
    ‖T x‖ ≤ ‖x‖ := norm_apply_le_of_symmetric_bounded_orbit T hT x (hbounded x)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
