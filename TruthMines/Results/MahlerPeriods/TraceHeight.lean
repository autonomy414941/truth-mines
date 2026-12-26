module

public import TruthMines.Results.MahlerPeriods.Representations
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Operations
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Trace.Basic

/-!
# Rational coordinates from the field trace

A sequence in one fixed number field, of logarithmic Weil height at most
linear in the index, belongs to a generating space. Use the trace-dual
basis so every coordinate is a sum of a fixed number of conjugates.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Filter Module Core.NumberTheory.Arith Core.NumberTheory.Transcendence
open scoped NumberField

/-- A complex sequence in a generating space of controlled coordinates. -/
def Generated (v : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, Controlled (x i)) ∧ v ∈ generators qbar x

/-- At most linear growth of absolute logarithmic height. -/
def LinearHeight {K : Type} [Field K] [CharZero K] (u : ℕ → K) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, height (u n) ≤ B * n

theorem LinearHeight.controlled {u : ℕ → ℚ} (h : LinearHeight u) : Controlled u := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun n => (u n).num, fun n => (u n).den, ?_⟩
  filter_upwards [h] with n hn
  have hd := (u n).den_pos
  rw [height_eq, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    Real.log_le_iff_le_exp (by positivity), Nat.cast_max, max_le_iff] at hn
  refine ⟨by positivity, ?_, ?_, by rw [Int.norm_natCast]; exact hn.2⟩
  · rw [Int.cast_natCast, Rat.den_mul_eq_num]
  · simpa only [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs, scale] using hn.1

variable {K : Type} [Field K] [NumberField K] {u : ℕ → K}

theorem trace_bound (x : K) :
    height (Algebra.trace ℚ K x) ≤ Real.log (Fintype.card (K →ₐ[ℚ] qbar)) +
      Fintype.card (K →ₐ[ℚ] qbar) * height x := by
  rw [← height_map (algebraMap ℚ qbar), trace_eq_sum_embeddings]
  simpa only [height_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    height_sum_le Finset.univ (fun σ : K →ₐ[ℚ] qbar => σ x)

theorem LinearHeight.trace_mul (h : LinearHeight u) (b : K) :
    LinearHeight (fun n => Algebra.trace ℚ K (u n * b)) := by
  obtain ⟨B, hB, h⟩ := h
  let d := Fintype.card (K →ₐ[ℚ] qbar)
  have hc : 0 ≤ Real.log d + d * height b :=
    add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (height_nonneg _))
  refine ⟨Real.log d + d * height b + d * B,
    add_nonneg hc (mul_nonneg (Nat.cast_nonneg _) hB), ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn h1
  refine (trace_bound _).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((height_mul_le _ _).trans (add_le_add hn le_rfl)) (Nat.cast_nonneg _))).trans ?_)
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  calc
    _ = (Real.log d + d * height b) + d * B * n := by dsimp [d]; ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add (le_mul_of_one_le_right hc h1') le_rfl

/-- Rationalization in a fixed number field, with any complex embedding. -/
theorem LinearHeight.generated (h : LinearHeight u) (σ : K →ₐ[ℚ] ℂ) :
    Generated (fun n => σ (u n)) := by
  let b := finBasis ℚ K
  let x (i : Fin (finrank ℚ K)) (n : ℕ) := b.traceDual.repr (u n) i
  let a (i : Fin (finrank ℚ K)) : qbar :=
    ⟨σ (b.traceDual i), mem_algebraicClosure_iff.mpr
      (IsAlgebraic.algHom σ (Algebra.IsAlgebraic.isAlgebraic _))⟩
  refine ⟨_, inferInstance, x, fun i => ?_, ?_⟩
  · simp only [x, Basis.traceDual_repr_apply, Algebra.traceForm_apply]
    exact (h.trace_mul (b i)).controlled
  · have he : (fun n => σ (u n)) = ∑ i, a i • complexify (x i) := by
      funext n
      conv_lhs => rw [← b.traceDual.sum_repr (u n)]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show σ (x i n • b.traceDual i) = x i n • σ (b.traceDual i) from σ.toLinearMap.map_smul _ _, Pi.smul_apply, complexify_apply]
      change (x i n) • σ (b.traceDual i) = σ (b.traceDual i) * (x i n : ℂ)
      rw [Rat.smul_def, mul_comm]
    rw [he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (mem_generators x i))

end TruthMines.MahlerPeriods
