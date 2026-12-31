module

public import TruthMines.Results.HyperDeck.Statement
import TruthMines.Results.HyperDeck.Detection
import TruthMines.Results.HyperDeck.Deck

/-!
# Proofs for reconstruction from ordinary and principal hypermatrix decks
-/

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Trace

namespace TruthMines.Results.HyperDeck

open Real Filter AverageTrace HyperTrace

/-- Uniform in the dimension and in the grouping of the axes. -/
public theorem grouped_reconstruction : Claim.grouped_reconstruction := by
  let p : Parameter := ⟨1/2,by norm_num,by norm_num⟩
  filter_upwards [horizon_eventually p] with n hn
  obtain ⟨R,H⟩ := hn
  intro d hd k ht hk m σ X Y hx hy he
  obtain ⟨K,hw,hD⟩ := parameters H hd
  by_contra hne
  obtain ⟨F,hF,hg⟩ := distinguish H hw le_rfl hx hy hne
  have hh := equal_value hk σ hx hy he hF (by exact_mod_cast hD.trans ht)
  rw [hh,sub_self,norm_zero] at hg
  exact (exp_pos _).not_ge hg

private lemma below_power (d : ℕ) {α : ℝ} (ha : 1/2 < α) :
    ∀ᶠ n : ℕ in atTop, (↑⌈threshold n d⌉₊:ℝ) ≤ (n:ℝ)^α := by
  let b := α - 1/2
  have hb : 0 < b := sub_pos.mpr ha
  let j := 136*d
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (tendsto_exp_div_pow_atTop j).comp (hh.const_mul_atTop hb)
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_ge_atTop 1),
    he.eventually (eventually_ge_atTop (5/b^j))] with n hn hs ht
  change 1 ≤ log n at hs
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hl := zero_lt_one.trans_le hs
  change 5/b^j ≤ exp (b*log n)/(b*log n)^j at ht
  rw [le_div_iff₀ (by positivity),mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity),
    mul_comm b] at ht
  have h₁ : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt hn'
  have h₂ : 1 ≤ √(n:ℝ)*(log n)^j :=
    one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hs)
  rw [show α = 1/2+b by unfold b; ring,rpow_add hn₀,← sqrt_eq_rpow,rpow_def_of_pos hn₀ b]
  unfold threshold
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  exact le_trans (by change 4*√(n:ℝ)*(log n)^j+1 ≤ _; linarith only [h₂])
    (mul_le_mul_of_nonneg_left ht (sqrt_nonneg (n:ℝ)))

/-- Zhong and Zhang, Problem 1. In every fixed dimension, every exponent
strictly between 1/2 and 1 works simultaneously for the ordinary and
principal decks. The explicit threshold is 4 sqrt(n) (log n)^(136d). -/
public theorem hypermatrix_deck_reconstruction : Claim.hypermatrix_deck_reconstruction := by
  intro d hd α ha ha'
  filter_upwards [grouped_reconstruction,below_power d ha,eventually_gt_atTop 1] with n hg ht hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hh : (n:ℝ)^α ≤ n := (rpow_le_rpow_of_exponent_le hn'.le ha'.le).trans_eq (rpow_one _)
  have hl := log_pos hn'
  refine ⟨_,Nat.ceil_pos.mpr (by unfold threshold; positivity),
    by exact_mod_cast ht.trans hh,ht,rfl,?_⟩
  intro l he hℓ X Y hx hy h
  have hu := hg d hd l (Nat.ceil_le.mp he) hℓ
  exact h.elim (hu d id X Y hx hy) (hu 1 (fun _ => 0) X Y hx hy)

end TruthMines.Results.HyperDeck
