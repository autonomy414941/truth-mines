module

public import TruthMines.Results.BlackwellTrim.Protocol
public import TruthMines.Results.BlackwellTrim.Pascal
public import TruthMines.Results.BlackwellPayload.Upgrade

/-!
# Pricing the two stages

Choosing k unmarked positions carries part of the private
payload. The same choice changes both the list size and the
length of the final tests. Bound their combined cost uniformly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload.Trim

open Finset Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
open scoped Classical BigOperators

variable {K t n l a m j k : ℕ} {r : ℝ}

theorem branch_cost (hm : m ≤ n) (hj : j ≤ m) (hr : 0 ≤ r) :
    ∃ k ≤ j, log (bound n m j k) + (↑(m-j+2*k) : ℝ)*r ≤
      n*log 2 + m*cost r + log ((m:ℝ)+1) + log 2 := by
  obtain ⟨k,hk,h⟩ := best_term hr (m-j) j
  refine ⟨k,hk,?_⟩
  rw [← Nat.cast_add,Nat.sub_add_cancel hj] at h
  have he := ratio (show m-j ≤ m by omega) (show k ≤ m-(m-j) by omega)
  rw [show m-(m-j) = j by omega,
    ← Nat.choose_symm (show m-j+k ≤ m by omega),show m-(m-j+k) = j-k by omega] at he
  have ha : 0 < count n j k := Nat.succ_pos _
  have hb := Nat.choose_pos (show j-k ≤ m by omega)
  rw [bound,Nat.cast_mul,log_mul (by positivity) (by positivity),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,he,rounding (hj.trans hm) hk]

private theorem label_budget (hm : m ≤ n) : bound n m j k ≤ 2^(2*n+1) := by
  rw [two_mul,add_assoc,pow_add]
  exact Nat.mul_le_mul ((Nat.choose_le_two_pow ..).trans
    (Nat.pow_le_pow_right (by decide) hm)) (count_le ..)

theorem cost_bounds : 0 ≤ cost best ∧ cost best ≤ 2*log 2 := by
  have hh : 0 ≤ best := by linarith only [log_two,best_lower]
  have hx : exp best ≤ 2 := by simpa only [exp_log (by norm_num : (0:ℝ) < 2)] using exp_le_exp.mpr best_le
  have he : exp (-best) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hp : 1 ≤ exp best + (1 - exp (-best)) := by linarith only [one_le_exp hh,he]
  refine ⟨log_nonneg hp,?_⟩
  have h := log_le_log (by linarith only [hp] : 0 < exp best + (1 - exp (-best)))
    (show exp best + (1 - exp (-best)) ≤ 2^2 by linarith only [hx,exp_pos (-best)])
  simpa [log_pow,cost] using h

theorem uniform_length (hK : 0 < K) (hw : Width K t l) (hm : m ≤ K*t)
    (hr : 0 < r) (hr' : r ≤ best) (hl : 0 < l) (ha : 0 < a)
    (hc : r*l ≤ log a) (hx : Exact (Fin a) l) :
    ∃ u : ℕ, r*u ≤ (↑(K*t) : ℝ)*log 2 + m*cost best + 13*t*log 2 ∧
      Exact (Msg (K*t) m) (K*t+u) := by
  let : Nonempty (Msg (K*t) m) := inhabited hm
  let B := (↑(K*t) : ℝ)*log 2 + m*cost best + 13*t*log 2
  have ht := hw.pos
  have hB : 0 ≤ B := by unfold B; have := log_two; have := cost_bounds.1; positivity
  refine ⟨⌊B/r⌋₊,?_,construct ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hB hr.le))
  intro j hj
  obtain ⟨k,hk,hs⟩ := branch_cost hm hj (hr.le.trans hr')
  have hd : 0 < bound (K*t) m j k := Nat.mul_pos
    (Nat.choose_pos (show j-k ≤ m by omega)) (Nat.succ_pos _)
  obtain ⟨u,hu,he⟩ := resolve_labels hK hw (message_bound _ m) hd
    (label_budget hm) hr (hr'.trans best_le) hl ha hc hx
  refine ⟨k,hk,u,Nat.le_floor ((le_div_iff₀ hr).mpr ?_),he⟩
  have hg := log_of_bound (Nat.succ_pos m) ((Nat.add_le_add_right hm 1).trans hw.overhead)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  rw [Nat.cast_succ] at hg
  rw [Nat.cast_add]
  unfold B
  linarith only [hs,hg,hu,mul_le_mul_of_nonneg_right ht' log_two.le,
    mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) (m-j+2*k))]

theorem upgrade : log (1 + exp (-cost best)) ≤ best :=
  fixed_point_of_cost cost_bounds.2 uniform_length

end TruthMines.BMC.Payload.Trim
