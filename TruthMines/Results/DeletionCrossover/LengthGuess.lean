module

public import TruthMines.Results.DeletionCrossover.Groups

/-!
# Charging the decoder for an unknown group length

Use geometric guessing weights with mean μ. The log cost is affine in
the actual length, so only its expectation is needed.
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

variable {μ R : ℝ}

def guess (μ : ℝ) (j : ℕ) : ℝ := (μ / (1+μ))^j / (1+μ)

lemma guess_pos (hμ : 0 < μ) (j : ℕ) : 0 < guess μ j := by unfold guess; positivity

lemma guess_budget (hμ : 0 < μ) (k : ℕ) : ∑ j ∈ range k, guess μ j ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step (j : ℕ) : guess μ (j+1) = μ/(1+μ) * guess μ j := by
      unfold guess
      rw [pow_succ]
      ring
    rw [sum_range_succ', guess, pow_zero]
    simp_rw [step]
    rw [← mul_sum]
    apply (add_le_add_left (mul_le_mul_of_nonneg_left ih
      (by positivity : 0 ≤ μ/(1+μ))) _).trans
    rw [mul_one, ← add_div, add_comm μ, div_self (by positivity)]

lemma guess_log (hμ : 0 < μ) (j : ℕ) :
    log (guess μ j) = (log μ - log (1+μ))*j - log (1+μ) := by
  rw [guess, log_div (by positivity) (by positivity), log_pow,
    log_div hμ.ne' (by positivity), mul_comm]

lemma guess_avg (a : Fin q) (hk : 0 < k) (hd' : d < 1) :
    let M := (1-d)*k
    M * (log M - 1 - M) ≤
      avg d (List.replicate k a) (fun y => log (guess M y.length)) := by
  intro M
  have hp := sub_pos.mpr hd'
  have hm : 0 < M := by unfold M; positivity
  simp_rw [guess_log hm]
  rw [avg_sub, avg_mul, avg_length, List.length_replicate, avg_const]
  change M * (log M - 1 - M) ≤ (log M - log (1+M))*M - log (1+M)
  have h := log_le_sub_one_of_pos (show 0 < 1+M by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 1+M by positivity)]

namespace Decoder

variable (T : Decoder q n d R)

/-- Average all candidate cuts before decoding the rest. -/
def cutScore (k : ℕ) (μ : ℝ) (a : Fin q) (z y : Word q) : ℝ :=
  ∑ j ∈ range (k+1), guess μ j * letterScore a j y * T.score z (y.drop j)

lemma cutScore_nonneg (hμ : 0 < μ) (a : Fin q) {z : Word q} (hz : z ∈ words q T.m)
    (y : Word q) : 0 ≤ T.cutScore k μ a z y :=
  sum_nonneg fun j _ => mul_nonneg (mul_nonneg (guess_pos hμ j).le
    (letterScore_nonneg a j y)) (T.nonneg z hz _)

lemma cutScore_budget (hμ : 0 < μ) (y : Word q) :
    ∑ a : Fin q, ∑ z ∈ words q T.m, T.cutScore k μ a z y ≤ (q:ℝ)^(T.m+1) := by
  have step (a : Fin q) (j : ℕ) :
      ∑ z ∈ words q T.m, guess μ j * letterScore a j y * T.score z (y.drop j) ≤
        guess μ j * letterScore a j y * (q:ℝ)^T.m := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (T.budget _) (mul_nonneg
      (guess_pos hμ j).le (letterScore_nonneg ..))
  have b (a : Fin q) : ∑ z ∈ words q T.m, T.cutScore k μ a z y ≤
      ∑ j ∈ range (k+1), guess μ j * letterScore a j y * (q:ℝ)^T.m := by
    unfold cutScore
    rw [sum_comm]
    exact sum_le_sum fun j _ => step a j
  apply (sum_le_sum (s := univ) (fun a _ => b a)).trans
  rw [sum_comm]
  have h (j : ℕ) : ∑ a : Fin q, guess μ j * letterScore a j y * (q:ℝ)^T.m ≤
      guess μ j * (q:ℝ)^(T.m+1) := by
    rw [← sum_mul, ← mul_sum, pow_succ, mul_comm ((q:ℝ)^T.m), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (letterScore_sum j y)
      (guess_pos hμ j).le) (by positivity)
  apply (sum_le_sum (s := range (k+1)) (fun j _ => h j)).trans
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (guess_budget hμ _)

lemma cutScore_true (hμ : 0 < μ) (a : Fin q) {z : Word q} (hz : z ∈ words q T.m)
    {w : Word q} (hw : w.length ≤ k) (y : Word q) :
    guess μ w.length * letterScore a w.length (w ++ y) * T.score z y ≤
      T.cutScore k μ a z (w ++ y) := by
  have h : w.length ∈ range (k+1) := mem_range.mpr (by omega)
  unfold cutScore
  apply le_trans _ (single_le_sum (f := fun j =>
    guess μ j * letterScore a j (w ++ y) * T.score z ((w ++ y).drop j))
    (fun j _ => mul_nonneg (mul_nonneg (guess_pos hμ j).le (letterScore_nonneg ..))
      (T.nonneg z hz _)) h)
  rw [List.drop_left]

end Decoder

end

end TruthMines.Results.DeletionCrossover
