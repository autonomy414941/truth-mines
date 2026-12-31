module

public import TruthMines.Results.RepeatChannel.Signal

/-!
# The achievable rate, including block ends and all run collisions
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q K : ℕ} {d ε : ℝ}

def achieved (q K : ℕ) (d : ℝ) :=
  baseRate q K d - K/q * (((q:ℝ)-K)⁻¹ * (2*K)) -
    log q * ((1-d)^2 * (((q:ℝ)-K)⁻¹ * d^K * (1-d)⁻¹))

def decoder (K : ℕ) (d ε : ℝ) (x : Word q) (z : Runs q) :=
  log (guess K d none (fun _ => 0) x (labels z) + ε)

lemma decoder_budget (hq : 2 ≤ q) (hk : K < q) (hd : 0 < d)
    (hd' : d < 1) (he : 0 < ε) (n : ℕ) (z : Runs q) :
    (input (source hk n)).E (fun x => exp (decoder K d ε x z)) ≤ 1 + ε := by
  have ht (x : Word q) : exp (decoder K d ε x z) =
      guess K d none (fun _ => 0) x (labels z) + ε :=
    exp_log (add_pos_of_nonneg_of_pos (guess_nn hq hd hd' ..) he)
  simp_rw [ht]
  rw [Experiment.add, Experiment.const]
  exact add_le_add (guess_budget hq hk hd hd' n _ _ _) le_rfl

lemma decoder_score (R : Durations) (hd : 0 < d) (hd' : d < 1)
    (K : ℕ) (ε : ℝ) (x : Word q) :
    (medium R hd hd' x).E (decoder K d ε x) =
      avg d x (signal K d ε none (fun _ => 0) x) :=
  medium_labels R hd hd' x (fun y => log (guess K d none (fun _ => 0) x y + ε))

lemma decoder_gain (R : Durations) (hq : 2 ≤ q) (hk : K < q) (hd : 0 < d)
    (hd' : d < 1) (he : 0 < ε) (n : ℕ) :
    achieved q K d * n ≤ test (medium R hd hd') (source hk n) (decoder K d ε) := by
  have ht (x : Word q) (_ : x.length = n) (hx : 0 < sourceWeight K x) :
      baseRate q K d * x.length - K/q * crosses K x - log q * ((1-d)^2 * pairs d x) ≤
      (medium R hd hd' x).E (decoder K d ε x) := by
    rw [decoder_score, mul_comm (baseRate q K d), div_mul_eq_mul_div]
    exact signal_start hq hk hd hd' he hx
  have hu := draw_mono hk n ht
  simp only [Experiment.sub, Experiment.mul, draw_length] at hu
  have hw := mul_le_mul_of_nonneg_left (average_crosses hk n)
    (by positivity : 0 ≤ (K:ℝ)/q)
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega) : (1:ℝ) ≤ q)
  have hr := mul_le_mul_of_nonneg_left (average_pairs hk hd hd' n)
    (mul_nonneg hl (sq_nonneg (1-d)))
  apply le_trans _ hu
  unfold achieved
  linarith only [hw,hr]

theorem achieved_info (R : Durations) (hq : 2 ≤ q) (hk : K < q)
    (hd : 0 < d) (hd' : d < 1) (n : ℕ) :
    achieved q K d * n ≤ info (medium R hd hd') (source hk n) := by
  apply le_of_forall_pos_le_add
  intro ε he
  exact (decoder_gain R hq hk hd hd' he n).trans
    (test_le _ _ _ ε (decoder_budget hq hk hd hd' he n))

/-- No hypothesis on the positive copy count is needed in this direction. -/
theorem achievable (V : Family) (hq : 2 ≤ q) (hk : K < q)
    (hd : 0 < d) (hd' : d < 1) :
    achieved q K d ≤ repeatCapacity q V hd hd' := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  exact rate_lower (source hk (n+1)) (fun m => medium (V m) hd hd')
    (achieved_info (V 0) hq hk hd hd' (n+1)) (by omega)

end

end TruthMines.Results.RepeatChannel
