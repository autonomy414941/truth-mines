module

public import TruthMines.Results.BlackwellPayload.Price

/-!
# Uniform length across all first outputs

Use a previously available code of rate r for the resolution stage,
and any R at least r in the price for the second round. The floor
of the resulting time bound works for every possible union.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload

open Finset Filter Real
open scoped Classical

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {K t n l a m j k : ℕ} {r R : ℝ}

theorem degree_pos (n m j k : ℕ) : 0 < degree n m j k :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.succ_pos _)

theorem count_le (n j k : ℕ) : count n j k ≤ 2^(n+1) := by
  unfold count
  rw [pow_succ]
  have hh := Nat.div_le_self (2^n) (j.choose k)
  have ht : 0 < 2^n := by positivity
  omega

theorem degree_le (hm : m ≤ n) (hk : k ≤ j) :
    degree n m j k ≤ 2^(2*n+1) := by
  have ha := count_le n j k
  rw [two_mul,add_assoc,pow_add]
  by_cases hj : j ≤ m
  · exact Nat.mul_le_mul ((Nat.choose_le_two_pow ..).trans
      (Nat.pow_le_pow_right (by decide) (by omega))) ha
  unfold degree
  rw [Nat.sub_eq_zero_of_le (by omega),zero_add,Nat.choose_self,one_mul]
  exact ha.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem rounding (hj : j ≤ n) (hk : k ≤ j) :
    log (count n j k) + log (j.choose k) ≤ log 2 + n*log 2 := by
  have hh : count n j k * j.choose k ≤ 2*2^n := by
    have hc := (Nat.choose_le_two_pow j k).trans (Nat.pow_le_pow_right (by decide) hj)
    unfold count
    rw [add_mul,one_mul]
    have ht := Nat.div_mul_le_self (2^n) (j.choose k)
    omega
  have ha : 0 < count n j k := Nat.succ_pos _
  have hb := Nat.choose_pos hk
  have he := log_le_log (by positivity) (show (count n j k : ℝ) * j.choose k ≤ 2*2^n by
    exact_mod_cast hh)
  rwa [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow] at he

theorem second (hm : m ≤ n) (hj : j ≤ m) (hr : 0 ≤ R) :
    ∃ k ≤ j, log (degree n m j k) + (m+(j:ℝ))*R ≤
      n*log 2 + m*price R + log ((m:ℝ)+1) + log 2 := by
  obtain ⟨k,hk,h⟩ := balance hj hr
  refine ⟨k,hk,?_⟩
  have ha : 0 < count n j k := Nat.succ_pos _
  have hb := Nat.choose_pos (show k ≤ m-j+k by omega)
  rw [degree,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  linarith only [h,rounding (hj.trans hm) hk]

theorem length (hK : 0 < K) (hw : Width K t l) (hm : m ≤ K*t)
    (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ log 2)
    (hl : 0 < l) (ha : 0 < a) (hc : r*l ≤ log a) (hx : Exact (Fin a) l) :
    ∃ u : ℕ, r*u ≤ (↑(K*t) : ℝ)*log 2 + m*price R + 13*t*log 2 ∧
      Exact (Msg (K*t) m) (K*t+u) := by
  let : Nonempty (Msg (K*t) m) := inhabited hm
  let B := (↑(K*t) : ℝ)*log 2 + m*price R + 13*t*log 2
  have hp : 0 ≤ price R := by linarith only [price_lower R,hr,hrR]
  have ht := hw.pos
  have hB : 0 ≤ B := by unfold B; have := ln2_pos; positivity
  refine ⟨⌊B/r⌋₊,?_,two_rounds _ _ _ ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hB hr.le))
  intro j hj
  obtain ⟨k,hk,hs⟩ := second hm hj (hr.le.trans hrR)
  obtain ⟨u,hu,he⟩ := resolve hK hw (message_bound _ m) (degree_pos _ _ _ _)
    (degree_le hm hk) hr (hrR.trans hR) hl ha hc hx
  refine ⟨k,hk,u,Nat.le_floor ((le_div_iff₀ hr).mpr ?_),he⟩
  have hg := log_of_bound (Nat.succ_pos m) ((Nat.add_le_add_right hm 1).trans hw.overhead)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  rw [Nat.cast_succ] at hg
  rw [Nat.cast_add,Nat.cast_add]
  unfold B
  linarith only [hs,hg,hu,mul_le_mul_of_nonneg_right ht' ln2_pos.le,
    mul_le_mul_of_nonneg_left hrR (show (0:ℝ) ≤ m+(j:ℝ) by positivity)]


end TruthMines.BMC.Payload
