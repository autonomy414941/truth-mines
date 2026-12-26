module

public import TruthMines.Results.BinaryMultiplyingChannel.Binning

/-!
# List sizes from conditional surprise

If the sender sees `x` and the receiver sees `y`, a list based only on `y`
and a rate slightly above the mean of `surprise x y` suffices. The count in
the numerator is the size of the receiver's current fibre, and that in the
denominator is the residual fibre after recovering the sender's symbol.
All logarithms until the final conversion to bits are natural.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real Topology
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y : Type} [Fintype Ω]

def count (y : Ω → Y) (b : Y) : ℕ := #{w | y w = b}

def logCount (y : Ω → Y) (w : Ω) : ℝ := log (count y (y w))

def both (x : Ω → X) (y : Ω → Y) (w : Ω) : X × Y := (x w, y w)

def surprise (x : Ω → X) (y : Ω → Y) (w : Ω) : ℝ :=
  logCount y w - logCount (both x y) w

theorem count_pos (y : Ω → Y) (w : Ω) : 0 < (count y (y w) : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr (show ({z | y z = y w} : Finset Ω).Nonempty from
    ⟨w, by simp⟩)

theorem count_le {x : Ω → X} {y : Ω → Y} {w : Ω} (h : ∀ z, x z = x w → y z = y w) :
    count x (x w) ≤ count y (y w) :=
  card_le_card fun _ h₁ ↦ mem_filter.mpr ⟨mem_univ _, h _ (mem_filter.mp h₁).2⟩

theorem surprise_nonneg (x : Ω → X) (y : Ω → Y) (w : Ω) : 0 ≤ surprise x y w := by
  apply sub_nonneg.mpr
  apply log_le_log (count_pos _ _)
  exact Nat.cast_le.mpr (count_le fun _ h ↦ congrArg Prod.snd h)

private def cond (x : Ω → X) (y : Ω → Y) (b : Y) (a : X) : ℝ :=
  (count (both x y) (a, b) : ℝ) / count y b

private theorem cond_nonneg (x : Ω → X) (y : Ω → Y) (b : Y) (a : X) :
    0 ≤ cond x y b a := by
  unfold cond
  positivity

private theorem cond_sum [Fintype X] (x : Ω → X) (y : Ω → Y) (b : Y) :
    ∑ a, cond x y b a ≤ 1 := by
  unfold cond
  rw [← sum_div]
  have hc : ∑ a, (count (both x y) (a, b) : ℝ) = count y b := by
    have e := sum_fiberwise ({w | y w = b} : Finset Ω) x (fun _ ↦ (1 : ℝ))
    simpa [count, filter_filter, both, and_comm] using e
  rw [hc]
  rcases (count y b).eq_zero_or_pos with h | h
  · simp [h]
  · exact (div_self (by positivity : (count y b : ℝ) ≠ 0)).le

private theorem cond_word (x : Ω → X) (y : Ω → Y) {n : ℕ} (w : Word Ω n) :
    (∏ i, cond x y (y (w i)) (x (w i))) = exp (-(∑ i, surprise x y (w i))) := by
  rw [← sum_neg_distrib, exp_sum]
  apply prod_congr rfl
  intro i _
  rw [surprise, neg_sub, logCount, logCount, exp_sub,
    exp_log (count_pos _ _), exp_log (count_pos _ _)]
  rfl

variable [Fintype X]

private def plausible (x : Ω → X) (y : Ω → Y) {n : ℕ} (b : Word Y n) (r : ℝ) :
    Finset (Word X n) :=
  {a | exp (-(n * r)) ≤ ∏ i, cond x y (b i) (a i)}

private theorem card_plausible (x : Ω → X) (y : Ω → Y) {n : ℕ} (b : Word Y n) (r : ℝ) :
    ((plausible x y b r).card : ℝ) ≤ exp (n * r) := by
  rw [← mul_le_mul_iff_left₀ (exp_pos (-(n * r))), ← exp_add, add_neg_cancel, exp_zero]
  let F (a : Word X n) := ∏ i, cond x y (b i) (a i)
  calc
    _ = ∑ _ ∈ plausible x y b r, exp (-(n * r)) := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ plausible x y b r, F a := sum_le_sum fun _ ha ↦ (mem_filter.mp ha).2
    _ ≤ ∑ a, F a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ ↦ prod_nonneg fun _ _ ↦ cond_nonneg _ _ _ _)
    _ = ∏ i, ∑ a, cond x y (b i) a :=
      (Fintype.prod_sum (κ := fun _ : Fin n ↦ X) (fun i a ↦ cond x y (b i) a)).symm
    _ ≤ 1 := prod_le_one₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ cond_nonneg _ _ _ _)
      fun _ _ ↦ cond_sum _ _ _

/-- Slepian–Wolf list estimate, uniform in the chosen bin alphabet. -/
theorem short_lists [Nonempty Ω] (x : Ω → X) (y : Ω → Y)
    {r ε : ℝ} (hr : avg (surprise x y) < r) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Word Y n → Finset (Word X n),
      ∀ (A : Type) [Fintype A], exp (n * r) ≤ Fintype.card A →
        listLoss A (fun w : Word Ω n ↦ x ∘ w) (fun w ↦ s (y ∘ w)) ≤ ε := by
  obtain ⟨b, hb, hbr⟩ := exists_between hr
  have he : Tendsto (fun n : ℕ ↦ exp (b - r) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (by linarith))
  filter_upwards [typical _ hb (half_pos hε), he.eventually
    (gt_mem_nhds (half_pos hε))] with n hn ht
  refine ⟨fun z ↦ plausible x y z b, ?_⟩
  intro A _ hA
  apply le_trans (b := avg (fun w : Word Ω n ↦
    ind ((n : ℝ) * b < ∑ i, surprise x y (w i)) + exp (b - r) ^ n))
  · apply avg_mono
    intro w
    apply add_le_add
    · simp [plausible, Function.comp_def, cond_word]
    · refine (div_le_div₀ (exp_pos _).le (card_plausible _ _ _ _)
        (exp_pos _) hA).trans ?_
      rw [← exp_sub, ← exp_nat_mul, mul_sub]
  · rw [avg_add _ (fun _ ↦ exp (b - r) ^ n), avg_const]
    linarith

end TruthMines.BMC
