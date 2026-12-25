module

public import TruthMines.Results.SpinTransport.Flow

/-!
# Dyadic time subdivision

A pairing between an increment and a test at time `2t` differs from twice
the pairing at time `t` by at most the product of the two increments. This
allows a bound of order `t` on that product to cost just a logarithm over
the entire time interval.
-/

open Matrix
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {G : Op ι}

private lemma mismatch (hG : Gᴴ = -G) (A B : Op ι) (t : ℝ) :
    pair A B - pair (flow G t A) B ≤ size A * size (step G t B) := by
  have he := (le_abs_self _).trans (pair_le (flow G t A) (step G t B))
  rwa [size_flow hG, step, pair_sub_r, pair_flow hG] at he

private lemma first_step (hG : Gᴴ = -G) (P Q : Op ι) {U : ℝ}
    (hu : ∀ t ∈ Set.Ioo (0:ℝ) 1, size (rate G P) * size (step G t Q) ≤ U) :
    pair (rate G P) Q ≤ pair (step G 1 P) Q + U := by
  obtain ⟨s,hs,he⟩ := pair_step_mvt G P Q zero_lt_one
  rw [he, one_mul, add_comm, ← sub_le_iff_le_add]
  exact (mismatch hG (rate G P) Q s).trans (hu s hs)

theorem dyadic_bound (hG : Gᴴ = -G) (P Q : Op ι) {U V W : ℝ} {k : ℕ}
    (hu : ∀ t ∈ Set.Ioo (0:ℝ) 1, size (rate G P) * size (step G t Q) ≤ U)
    (hv : ∀ j < k, size (step G (2^j) P) * size (step G (2^j) Q) ≤ V * 2^j)
    (hw : size (step G (2^k) P) * size Q ≤ W * 2^k) :
    pair (rate G P) Q ≤ W + (U + k*V) := by
  have aux (i : ℕ) (hi : i ≤ k) :
      2^i * pair (rate G P) Q ≤ pair (step G (2^i) P) Q + (U + i*V) * 2^i := by
    induction i with
    | zero => simpa using first_step hG P Q hu
    | succ i ih =>
      have hh := (mismatch hG (step G (2^i) P) Q (2^i)).trans (hv i hi)
      rw [pow_succ', step_twice, pair_add_l, Nat.cast_succ]
      have hn := (mul_nonneg (size_nn _) (size_nn _)).trans (hv i hi)
      linarith only [ih (by omega), hh, hn]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^k by positivity)).mp
  have hh := ((le_abs_self _).trans (pair_le _ _)).trans hw
  linarith only [aux k le_rfl, hh]

end TruthMines.Results.SpinTransport
