module

public import TruthMines.Results.BlackwellInterleave.Packets

/-!
# Selecting one profile close to the required proportions

There are at most n+1 possible counts among n positions. The mean
penalty for specifying this count is sublinear. The contribution from
atypical counts to the positive part of the score is also sublinear.
Hence at least one typical count retains the required payoff.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

open Sharp
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y : Type} [Fintype Ω] [Nonempty Ω] {δ ε : ℝ} {n : ℕ}

def Around (p δ : ℝ) (i : Fin (n+1)) : Prop :=
  n * (p-δ) ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ n * (p+δ)

theorem rare (F : Ω → Prop) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, avg (fun w : Word Ω n ↦
      ind (¬Around (portion F) δ (level F w))) < ε := by
  let a (w : Ω) := ind (F w)
  have hu : avg a < portion F + δ := lt_add_of_pos_right _ hδ
  have hl : avg (fun w ↦ (-1:ℝ) * a w) < -(portion F - δ) := by
    rw [avg_const_mul]
    change -1 * portion F < _
    linarith
  filter_upwards [typical _ hu (half_pos hε),typical _ hl (half_pos hε)] with n hn hm
  refine lt_of_le_of_lt ?_ ((add_lt_add hn hm).trans_eq (add_halves ε))
  rw [← avg_add]
  apply avg_mono
  intro w
  have hh : ((level F w).val : ℝ) = ∑ i, a (w i) := weight_real (F ∘ w)
  rw [← mul_sum,← hh]
  by_cases h : Around (portion F) δ (level F w)
  · rw [ind_false (not_not.mpr h)]
    exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  rw [ind_true h]
  rw [Around,not_and_or] at h
  rcases h with h | h
  · rw [ind_true (by linarith : (n:ℝ) * -(portion F - δ) < -1 * (level F w).val)]
    exact le_add_of_nonneg_left (ind_nonneg _)
  · rw [ind_true (lt_of_not_ge h)]
    exact le_add_of_nonneg_right (ind_nonneg _)

private def loss {J : Type} (f : Ω → J) (w : Ω) :=
  log (mass Ω) - log (mass {v // f v = f w})

omit [Nonempty Ω] in
private theorem loss_at {J : Type} (f : Ω → J) (w : Ω) : 0 ≤ loss f w := by
  have : Nonempty {v // f v = f w} := ⟨w,rfl⟩
  apply sub_nonneg.mpr (log_le_log (mass_pos {v // f v = f w}) _)
  exact Nat.cast_le.mpr (Fintype.card_subtype_le _)

private theorem loss_mean {J : Type} [Fintype J] (f : Ω → J) :
    avg (fun w ↦ 2 * loss f w) ≤ 2 * log (mass J) := by
  have he : loss f = fun w ↦ log (mass Ω) - logCount f w := by
    funext w
    rw [loss,logCount,count_eq]
  rw [avg_const_mul,he,avg_sub (fun _ ↦ log (mass Ω)) (logCount f),avg_const]
  exact mul_le_mul_of_nonneg_left (H.upper f) (by norm_num)

omit [Nonempty Ω] in
private theorem bounded (c : Ω → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ w, c w ≤ avg c - ε + M := by
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨|C-(avg c-ε)|+1,by positivity,fun w ↦ ?_⟩
  linarith [show c w ≤ C from hC ⟨w,rfl⟩,le_abs_self (C-(avg c-ε))]

variable [Fintype X] [Fintype Y] {x : Ω → X} {y : Ω → Y} {c : Ω → ℝ}

theorem Plan.select (h : Plan x y c) (F : Ω → Prop) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ i : Fin (n+1), Around (portion F) δ i ∧
      Nonempty {w : Word Ω n // level F w = i} ∧
      Profit (piece (level F) i (block n x)) (piece (level F) i (block n y))
        (n * (avg c - ε)) := by
  obtain ⟨M,hM,hc⟩ := bounded (ε := ε) c
  filter_upwards [rare F hδ (show 0 < ε/2/M by positivity),log_cost _ (half_pos hε),
    eventually_gt_atTop 0] with n hn hm hk
  let : DecidableEq (Fin (n+1)) := fun _ _ ↦ Classical.propDecidable _
  let f : Word Ω n → Fin (n+1) := level F
  let z (w : Word Ω n) := ind (¬Around (portion F) δ (f w))
  let r := avg c - ε
  by_contra! hbad
  have hu (w : Word Ω n) : avg (piece f (f w) (score n c)) ≤
      n*r + 2 * loss f w + n*M*z w := by
    have hh : Nonempty {v // f v = f w} := ⟨w,rfl⟩
    by_cases hw : Around (portion F) δ (f w)
    · have hp := (h.packet n).profile f (f w)
      have ht : avg (piece f (f w) (score n c)) - 2*loss f w < n*r := by
        by_contra! h₁
        exact hbad (f w) hw hh (Profit.inst (hp.mono h₁))
      rw [show z w = 0 from ind_false (not_not.mpr hw)]
      linarith
    · have hb : avg (piece f (f w) (score n c)) ≤ n*(r+M) := by
        rw [← avg_const (α := {v // f v = f w}) ((n:ℝ)*(r+M))]
        apply avg_mono
        intro v
        change ∑ i, c (v.val i) ≤ _
        simpa [nsmul_eq_mul,r,mul_add] using sum_le_sum (s := univ) (fun i _ ↦ hc (v.val i))
      rw [show z w = 1 from ind_true hw]
      linarith [loss_at f w]
  have hs := avg_mono hu
  rw [show (fun w ↦ avg (piece f (f w) (score n c))) =
      (fun i ↦ avg (piece f i (score n c))) ∘ f from rfl,mean_pieces,
    show avg (score n c) = (n:ℝ)*avg c from avg_blocks c n,
    avg_add (fun w ↦ n*r + 2*loss f w) (fun w ↦ n*M*z w),
    avg_add (fun _ ↦ n*r) (fun w ↦ 2*loss f w),avg_const,avg_const_mul _ z] at hs
  have he := (loss_mean f).trans hm
  have hz : avg z * M < ε/2 := (lt_div_iff₀ hM).mp hn
  unfold r at hs
  linarith [mul_lt_mul_of_pos_left hz (Nat.cast_pos.mpr hk : (0:ℝ)<n)]

end TruthMines.BMC.Corner.Interleave
