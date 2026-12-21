module

public import TruthMines.BlackwellConverse.Success
public import TruthMines.BlackwellConverse.Certificate
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An exponential upper bound at sum rates above 1.278166 bits per use

`Talk` permits arbitrary deterministic feedback codes. At every use the
inputs can depend on the respective messages and on all common outputs.
Message sets need not have equal or power-of-two sizes.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Real Converse
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- If the sum of the two rates is at least `2 * (0.639083 + γ)` bits per
use, the probability of joint success is at most `exp (-n * γ² / 1024)`. -/
theorem blackwell_exponential_converse {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hr : 2 * (0.639083 + γ) * n * log 2 ≤
      log (Fintype.card A) + log (Fintype.card B)) :
    1 - error f g ≤ exp (-(n : ℝ) * γ^2 / 1024) := by
  obtain ⟨rule⟩ := Table.rule_exists
  have hw : 0 ≤ Table.weight := by norm_num [Table.weight, Table.total, Table.share]
  have hw' : Table.weight ≤ 1 := by norm_num [Table.weight, Table.total, Table.share]
  have hc : Table.cap ≤ 2 * 0.639083 * log 2 := by
    norm_num [Table.cap, Table.limit, Table.scale]
    linarith [log_two_gt_d9]
  refine (success_bound rule hw hw' (show 0 ≤ γ / 512 by positivity)
    (by linarith) talk).trans (exp_le_exp.mpr ?_)
  rw [div_le_iff₀ (by positivity)]
  unfold cumulant
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hl : (2/3 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left hr hγ,
    mul_le_mul_of_nonneg_left hc (mul_nonneg hn hγ),
    mul_le_mul_of_nonneg_left hl (mul_nonneg hn (sq_nonneg γ)),
    mul_le_mul_of_nonneg_left hγ' (mul_nonneg hn (sq_nonneg γ)),
    mul_nonneg hn (sq_nonneg γ)]

/-- Equal rates in the closure, permitting arbitrarily large block lengths.
The two finite message sets are independent and uniform. -/
def SymmetricAchievable (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n a b : ℕ, N ≤ n ∧ 0 < a ∧ 0 < b ∧
    (r - ε) * n * log 2 ≤ log a ∧ (r - ε) * n * log 2 ≤ log b ∧
    ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
      Talk n f g ∧ error f g ≤ ε

def symmetricCapacity : ℝ := sSup {r | SymmetricAchievable r}

private theorem zero_achievable : SymmetricAchievable 0 := by
  intro ε hε n
  let x : Fin 1 → Word Bool n := fun _ _ ↦ false
  have ht := (talk_word n x x).post (fun _ _ ↦ (0 : Fin 1)) (fun _ _ ↦ (0 : Fin 1))
  have hz : (0 - ε) * n * log 2 ≤ log (↑(1 : ℕ)) := by
    simp only [Nat.cast_one, log_one, zero_sub, neg_mul, neg_nonpos]
    exact mul_nonneg (by positivity) (log_pos (by norm_num)).le
  refine ⟨n, 1, 1, le_rfl, Nat.one_pos, Nat.one_pos, hz, hz, _, _, ht, ?_⟩
  have h (a b : Fin 1) : ind (0 ≠ b ∨ 0 ≠ a) = 0 :=
    ind_false (not_or.mpr ⟨not_not.mpr (Subsingleton.elim ..), not_not.mpr (Subsingleton.elim ..)⟩)
  simpa only [error, h, avg_const] using hε.le

theorem SymmetricAchievable.le {r : ℝ} (hr : SymmetricAchievable r) : r ≤ 0.639083 := by
  by_contra! h
  let γ := min ((r - 0.639083)/2) (1/2)
  have hγ : 0 < γ := lt_min (by linarith) (by norm_num)
  have hsmall : γ ≤ 1/2 := min_le_right ..
  have hr' : 0.639083 + γ ≤ r - γ := by
    linarith [show γ ≤ (r - 0.639083)/2 from min_le_left ..]
  obtain ⟨N, hN⟩ := exists_nat_gt (1024 / γ^2)
  obtain ⟨n, a, b, hn, ha, hb, hra, hrb, f, g, ht, he⟩ := hr γ hγ N
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  have hs := blackwell_exponential_converse ht hγ.le (by linarith) (by
    simp only [Fintype.card_fin]
    have hm := mul_le_mul_of_nonneg_right hr'
      (mul_nonneg (Nat.cast_nonneg n) (log_pos (show (1:ℝ) < 2 by norm_num)).le)
    linarith)
  have hg : 1024 < (n : ℝ) * γ^2 :=
    (div_lt_iff₀ (by positivity)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hd : exp (-(n : ℝ) * γ^2 / 1024) < 1 / 2 := by
    rw [neg_mul, neg_div, exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      ((show 2 < (n : ℝ) * γ^2 / 1024 + 1 by linarith).trans_le (add_one_le_exp _))
  linarith

/-- Blackwell's symmetric capacity is at most 0.639083 bits per use. -/
theorem symmetricCapacity_le : symmetricCapacity ≤ 0.639083 := by
  exact csSup_le ⟨0, zero_achievable⟩ (fun _ hr ↦ SymmetricAchievable.le hr)

end TruthMines.BMC
