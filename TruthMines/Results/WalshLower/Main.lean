module

public import TruthMines.Results.WalshLower.Selector
public import TruthMines.Results.WalshLower.Correction
public import TruthMines.Results.WalshLower.Norm
public import TruthMines.Results.WalshLower.Budget

/-!
# Real Boolean Bohnenblust–Hille constants strictly above two
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

/-- The immediate gain from the selector construction at degree 64. -/
theorem degree_sixty_four_proof : Beats 64 (2123/1000) := by
  obtain ⟨hs,h⟩ := seed_eight 8
  apply beats_of_flat (by decide) (by rw [hs]; decide) (by rw [hs]) h.bounded
    h.degree (by positivity) (by norm_num) h.flat
  rw [h.mass]
  norm_num

private theorem seed_error : 1 - (1-1/2^16:ℝ)^8 ≤ 1/8192 := by norm_num

private theorem large_group {m d : ℕ} (hm : 10000 ≤ m)
    (hl : 707456*m ≤ d) (hu : d < 707456*(m+1)) :
    Beats d (207/100) := by
  obtain ⟨hs,h⟩ := seed_eight 16
  rename_i ι inst dec f
  change Fintype.card ι = 3072 at hs
  change Seed f 128 (1/2^135) ((1-1/2^16)^8) at h
  have he : 1 - energy f ≤ 1/8192 := h.mass.symm ▸ seed_error
  have hc : ∀ a, |coeff (correction f) a| ≤ 1/8192 :=
    fun a => (coeff_le _ a).trans ((mean_cost h.bounded).trans he)
  let N := 5504*m
  let g := trimmed f (correction f) N m
  have hn : Fintype.card (Fin N × ι) = N*3072 := by
    rw [Fintype.card_prod, Fintype.card_fin, hs]
  have hg : Degree g d := by
    have hg' := trimmed_degree h.degree hs.le (by decide) (correction f) N m
    exact fun a ha => hg' a (lt_of_le_of_lt (by unfold N; omega) ha)
  have hf : ∀ a, |coeff g a| ≤ (1/2)^(742904*m) := by
    intro a
    apply group_amplitude
    rw [div_pow (1:ℝ) 2 135, one_pow]
    have hh := trimmed_flat (by positivity) (by norm_num) (by norm_num) h.flat hc N m a
    exact hh
  have hem : 1/2 ≤ (energy g)^(d+1) :=
    power_mass hm hu (expect_nonneg fun _ _ => sq_nonneg _) (average_loss h.bounded he N m)
  exact beats_of_flat (by omega) (by rw [hn]; unfold N; omega) (by rw [hn]; unfold N; omega)
    (trimmed_sup h.bounded N m) hg (by positivity) (by norm_num) hf
    ((power_price hm hu).trans_le hem)

/-- For every sufficiently large degree, the optimal constant for real
Boolean Bohnenblust–Hille exceeds 2.07. Every witness uses at most
24d variables. -/
theorem boolean_bohnenblust_gt_two_proof (d : ℕ) (hd : 7074560000 ≤ d) :
    Beats d (207/100) := by
  exact large_group (m := d / 707456) (by omega)
    (Nat.mul_div_le d _) (Nat.lt_mul_div_succ d (by decide))

end TruthMines.Results.WalshLower
