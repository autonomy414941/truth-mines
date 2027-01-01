module

public import TruthMines.Results.BlackwellPulse.Predictions
public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions

/-!
# A sequence of supporting lines at the endpoint

For each sufficiently large integer k the forward rate is at
most k times the reverse deficit, plus 4k(16/k)^k nats per use.
The finite estimate holds for every pair of message alphabets
and any perfectly decoded feedback protocol.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
variable {k : ℕ} (h : Large k)

include h

private theorem log_charge : -log (charge k) ≤ log 2 + 4*loss k := by
  have hp := h.charge_pos
  have hh := log_le_sub_one_of_pos (by positivity : 0 < 1 / (2 * charge k))
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) hp.ne'] at hh
  have he : 1 / (2 * charge k) - 1 ≤ 4 * loss k := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    have hn : 0 ≤ loss k := by unfold loss small; positivity
    unfold charge
    linarith only [mul_nonneg hn (sub_nonneg.mpr h.low_loss)]
  linarith

theorem finite_upper {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {n : ℕ} {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) (he : ∀ a b, f a b = b ∧ g a b = a) :
    log (Fintype.card A) + k * log (Fintype.card B) ≤ n * (k * (log 2 + 4*loss k)) := by
  obtain ⟨r,hr,hb⟩ := rule_exists h
  have hh := overlap_bound r h.two talk he
  rw [hr,hb] at hh
  have ha : 0 < (Fintype.card A:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 < (Fintype.card B:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp := h.charge_pos
  have ht := log_le_log (by positivity) hh
  rw [log_pow,log_mul ha.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_rpow hc,log_pow,log_mul hc.ne' (by positivity),
    log_pow,Nat.cast_sub (le_of_lt h.two),Nat.cast_one] at ht
  have hn : (0:ℝ) < k := Nat.cast_pos.mpr (zero_lt_one.trans h.two)
  have he' : (k:ℝ) * small k = 1 := mul_inv_cancel₀ hn.ne'
  linarith only [ht,congrArg (· * log (Fintype.card B)) he',
    mul_le_mul_of_nonneg_left (log_charge h) (show (0:ℝ) ≤ n*(k:ℝ) by positivity)]

theorem pair_upper {a b : ℝ} (hz : ZeroErrorPair a b) :
    a + k*b ≤ k * (log 2 + 4*loss k) := by
  by_contra! hlt
  let ε := (a + k*b - k*(log 2 + 4*loss k))/(2*(1+k))
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hp : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hm : k*(log 2 + 4*loss k) < a-ε+k*(b-ε) := by
    have hu : ε * (2*(1+k)) = a + k*b - k*(log 2 + 4*loss k) :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hu,hlt]
  obtain ⟨n,x,y,hn,hx,hy,h₁,h₂,f,g,ht,he⟩ := hz ε hp
  let _ : NeZero x := ⟨hx.ne'⟩
  let _ : NeZero y := ⟨hy.ne'⟩
  have hu := finite_upper h ht he
  rw [Fintype.card_fin,Fintype.card_fin] at hu
  linarith only [hu,h₁,mul_le_mul_of_nonneg_left h₂ hk,
    mul_lt_mul_of_pos_left hm (Nat.cast_pos.mpr hn)]


end TruthMines.BMC.Pulse
