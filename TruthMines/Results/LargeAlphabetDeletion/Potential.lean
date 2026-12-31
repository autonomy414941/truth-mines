module

public import TruthMines.Results.LargeAlphabetDeletion.SharpPrice

/-!
# Normalizing the trace weights

Add ε times the repeat count at the front of the current trace as a
boundary potential. When the suffix already starts with a repeat, the
potential drop can absorb a bounded surcharge for all sufficiently large
q. Otherwise the double-hit term vanishes.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

lemma exp_sum_excess {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, exp (f i) ≤ s.card + (exp (∑ i ∈ s, f i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, exp_add]
    have h := mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (hf a)))
      (sub_nonneg.mpr (one_le_exp_iff.mpr (sum_nonneg (s := s) (fun i _ => hf i))))
    linarith

lemma flag_cases (y : Word q) : flag y = 0 ∨ 1 ≤ flag y := by
  cases y with
  | nil => exact Or.inl rfl
  | cons a y => rw [flag, nearHits]; unfold hit; split <;> split <;> norm_num

lemma flag_le (y : Word q) : flag y ≤ 2 := by
  cases y with
  | nil => norm_num [flag]
  | cons a y =>
    rw [flag, nearHits]
    linarith only [hit_le_one a 0 y, hit_le_one a 1 y]

lemma nearHits_sum (y : Word q) : ∑ a : Fin q, nearHits a y ≤ 2 := by
  simp only [nearHits, sum_add_distrib]
  linarith only [hit_sum 0 y, hit_sum 1 y]

def increment (d ε K : ℝ) (a : Fin q) (y : Word q) : ℝ :=
  tariff d ε K a y + ε * flag (a::y)

lemma increment_nonneg (hd : 0 < d) (hd' : d < 1) {ε K : ℝ} (he : 0 < ε) (hk : 0 < K)
    (a : Fin q) (y : Word q) : 0 ≤ increment d ε K a y :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (swapPrice_pos hd hd').le (hit_nonneg _ _ _))
    (mul_nonneg he.le (add_nonneg (nearHits_nonneg _ _) (hit_nonneg _ _ _))))
    (mul_nonneg hk.le (doubleHit_nonneg _ _))) (mul_nonneg he.le (flag_nonneg _))

lemma increment_sum (hd : 0 < d) (hd' : d < 1) {ε K : ℝ} (he : 0 < ε) (hk : 0 < K)
    (y : Word q) : ∑ a : Fin q, increment d ε K a y ≤ swapPrice d + 5*ε + 2*K*flag y := by
  have hf (a : Fin q) : flag (a::y) = nearHits a y := rfl
  simp only [increment, tariff, hf, doubleHit, sum_add_distrib, ← mul_sum, ← sum_mul]
  linarith only [mul_le_mul_of_nonneg_left (hit_sum 0 y) (swapPrice_pos hd hd').le,
    mul_le_mul_of_nonneg_left (nearHits_sum y) he.le,
    mul_le_mul_of_nonneg_left (hit_sum 2 y) he.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nearHits_sum y)
      (flag_nonneg y)) hk.le]

/-- Excess partition mass allowed at accuracy ε. -/
def slack (d ε : ℝ) := exp (swapPrice d + 5*ε) - 1

lemma slack_pos (hd : 0 < d) (hd' : d < 1) {ε : ℝ} (he : 0 < ε) : 0 < slack d ε :=
  sub_pos.mpr (one_lt_exp_iff.mpr (add_pos (swapPrice_pos hd hd') (by positivity)))

def large (q : ℕ) (d ε K : ℝ) : Prop :=
  exp (swapPrice d + 5*ε + 4*K) - 1 ≤ q * ε

lemma eventually_large (d K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℕ in Filter.atTop, large q d ε K := by
  have h := (Filter.tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)))
    ((exp (swapPrice d + 5*ε + 4*K) - 1)/ε)
  exact h.mono fun _ hq => (div_le_iff₀ he).mp hq

theorem partition (hd : 0 < d) (hd' : d < 1) {ε K : ℝ} (he : 0 < ε) (hk : 0 < K)
    (hl : large q d ε K) (y : Word q) :
    ∑ a : Fin q, exp (increment d ε K a y) ≤ ((q:ℝ)+slack d ε)*exp (ε*flag y) := by
  have h := exp_sum_excess (univ : Finset (Fin q)) (fun a => increment d ε K a y)
    (fun a => increment_nonneg hd hd' he hk a y)
  rw [card_univ, Fintype.card_fin] at h
  apply h.trans
  have t := increment_sum hd hd' he hk y
  rcases flag_cases y with hy|hy
  · rw [hy, mul_zero, add_zero] at t
    rw [hy, mul_zero, exp_zero, mul_one]
    unfold slack
    linarith only [exp_le_exp.mpr t]
  have u : ∑ a : Fin q, increment d ε K a y ≤ swapPrice d + 5*ε + 4*K := by
    linarith only [t, mul_le_mul_of_nonneg_left (flag_le y) hk.le]
  have e : ε+1 ≤ exp (ε*flag y) :=
    (add_le_add_left (le_mul_of_one_le_right he.le hy) 1).trans (add_one_le_exp _)
  have f := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg q : (0:ℝ) ≤ q)
  have g := mul_nonneg (slack_pos hd hd' he).le (exp_pos (ε*flag y)).le
  unfold large at hl
  linarith only [hl, exp_le_exp.mpr u, f, g]

end

end TruthMines.Results.LargeAlphabetDeletion
