module

public import TruthMines.Results.BernoulliEndpoint.Price

/-!
# An entropy bound for the uniform exponential sum
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G : Type} [Fintype G]

def gap (p : Law G) : ℝ := log (Fintype.card G) - p.H

/-- Finite Gibbs variational inequality with counting measure. -/
lemma gibbs (p : Law G) (f : G → ℝ) (hf : ∀ x, 0 < f x) :
    p.H + p.E (fun x ↦ log (f x)) ≤ log (∑ x, f x) := by
  let g x := f x / p.p x
  have hp (x) (hx : x ∈ p.s) : 0 < g x := div_pos (hf _) (p.pos hx)
  have he : p.E g ≤ ∑ x, f x := by
    refine le_trans (b := ∑ x ∈ p.s, f x) (le_of_eq ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ (hf x).le)
    exact sum_congr rfl fun x hx ↦ mul_div_cancel₀ _ (p.pos hx).ne'
  refine le_trans (le_of_eq ?_) ((p.log_mean hp).trans
    (log_le_log (avg_pos p hp) he))
  rw [Law.H, ← p.add]
  exact p.congr fun x hx ↦ by
    dsimp [g]
    rw [log_div (hf x).ne' (p.pos hx).ne']
    ring

lemma gap_nonneg (p : Law G) : 0 ≤ gap p := by
  simpa [gap, sub_nonneg] using gibbs p (fun _ ↦ 1) (fun _ ↦ one_pos)

variable [AddCommGroup G]

lemma cardR_pos (G : Type) [Fintype G] [Nonempty G] :
    0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos

lemma partition_positive (d : G → ℝ) : 0 < ∑ x, exp (-d x) :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

lemma partition_pair (d f : G → ℝ) (hf : ∀ x y, d (x - y) ≤ f x + f y) :
    (∑ x, exp (-f x)) ^ 2 ≤ (Fintype.card G : ℝ) * ∑ x, exp (-d x) := by
  rw [sq, sum_mul]
  have h (x : G) : exp (-f x) * (∑ y, exp (-f y)) ≤ ∑ y, exp (-d y) := by
    rw [mul_sum]
    refine le_trans (b := ∑ y, exp (-d (x-y))) ?_ (le_of_eq ?_)
    · exact sum_le_sum fun y _ ↦ by
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith [hf x y])
    · exact Equiv.sum_comp (Equiv.subLeft x) (fun y ↦ exp (-d y))
  simpa using sum_le_sum (s := univ) (fun x _ ↦ h x)

lemma Price.partition {p : Law G} {d : G → ℝ} {r : ℝ} (hd : Price p d r) :
    log (Fintype.card G) - log (∑ x, exp (-d x)) ≤ 2 * (gap p + r) := by
  obtain ⟨A,q,f,hf,hr⟩ := hd
  let g x := q.E fun a ↦ exp (-f a x)
  have hg (x) : 0 < g x := exp_mean_pos q _
  have he := gibbs p g hg
  have hsum : (∑ x, g x) ^ 2 ≤ (Fintype.card G : ℝ) * ∑ x, exp (-d x) := by
    let B := (Fintype.card G : ℝ) * ∑ x, exp (-d x)
    have h : ∑ x, g x ≤ √B := by
      unfold g
      rw [← avg_sum]
      exact q.bound fun a _ ↦ le_sqrt_of_sq_le (partition_pair d (f a) (hf a))
    exact (pow_le_pow_left₀ (sum_nonneg fun x _ ↦ (hg x).le) h 2).trans_eq
      (sq_sqrt (mul_nonneg (cardR_pos G).le (partition_positive d).le))
  have hp : 0 < ∑ x, g x := sum_pos (fun x _ ↦ hg x) univ_nonempty
  have hv := log_le_log (pow_pos hp _) hsum
  rw [log_pow, log_mul (cardR_pos G).ne' (partition_positive d).ne'] at hv
  change p.E (fun x ↦ -log (g x)) ≤ r at hr
  rw [avg_neg] at hr
  unfold gap
  norm_num at hv
  linarith

end TruthMines.Results.BernoulliEndpoint
