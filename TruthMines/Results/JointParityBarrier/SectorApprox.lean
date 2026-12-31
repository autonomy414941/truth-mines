module
public import TruthMines.Results.JointParityBarrier.SectorFilter
public import TruthMines.Results.JointParityBarrier.LogicalSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Amplifying a sector test to an operator close to a logical reflection on the reference state. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {σ I : Type} [DecidableEq σ] [Fintype σ] [Fintype I]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


@[expose] public def boost (H : EndE) (b : ℝ) (j : ℕ) : EndE :=
  (-growth b j) • (1 : EndE) + (2:ℝ) • test H b j

omit [CompleteSpace E] in
public theorem boost_comm {R H : EndE} (h : Commute R H) (b : ℝ) (j : ℕ) :
    Commute R (boost H b j) :=
  ((Commute.one_right R).smul_right _).add_right ((test_comm h b j).smul_right _)

public theorem boost_self {H : EndE} (h : star H = H) (b : ℝ) (j : ℕ) :
    star (boost H b j) = boost H b j := by
  simp only [boost, star_add, star_smul, star_trivial, star_one, test_self h]

public theorem growth_cost {b c : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hb' : b ≤ 1) (j : ℕ) :
    growth b j ≤ budget 0 c j := by
  induction j with
  | zero => rw [growth, budget]; linarith
  | succ j ih =>
    rw [growth, budget, mul_zero, pow_zero, mul_one]
    have hh := pow_le_pow_left₀ (zero_le_one.trans (growth_ge hb j)) ih 2
    linarith only [hh]

omit [CompleteSpace E] in
public theorem expands.boost_bound {G : Grading E σ} {side : Bool}
    {H : Label n → E →L[ℂ] E} {b c : ℝ} (h : expands G side H k c)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hb' : b ≤ 1) (j : ℕ) :
    expands G side (fun s => boost (H s) b j) (2^j*k) (3 * budget 0 c j) := by
  apply (h.filter hb hb' j).shift (-growth b j) 2
  rw [abs_neg, abs_of_nonneg (zero_le_one.trans (growth_ge hb j)),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [growth_cost hc hb hb' j]

variable {u : E} {b : ℝ}

public theorem projection.remainder {F : EndE} (hf : projection F) (x : E) :
    ‖x - F x‖ ≤ ‖x‖ := by
  have he : ‖F x‖^2 = ⟪x, F x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, move hf.1, hf.fix]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real]
  linarith only [he, sq_nonneg ‖F x‖]

public theorem Selects.approx {P H F : EndE} (h : Selects u P H F b) (hb : 0 ≤ b)
    (hp : reflection P) (hu : ‖u‖ = 1) (j : ℕ) :
    ‖(P * boost H b j) u - growth b j • u‖ ≤ 2 := by
  have h₁ : boost H b j u - growth b j • P u =
      (2:ℝ) • test H b j (u - F u) := by
    have h₂ : P u = (2:ℝ) • F u - u := by rw [h.match_state, add_sub_cancel_left]
    rw [boost, add_apply, smul_apply, one_apply_eq_self, smul_apply, h₂, map_sub, h.eigen]
    module
  have h₂ : F (u - F u) = 0 := by rw [map_sub, h.proj.fix, sub_self]
  have h₃ := (h.contract hb j h₂).trans ((h.proj.remainder u).trans hu.le)
  have hid : (P * boost H b j) u - growth b j • u =
      P (boost H b j u - growth b j • P u) := by
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower, hp.invert, mul_apply_eq_comp]
  rw [hid, hp.iso, h₁, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h₃]

omit [CompleteSpace E] in
public theorem average_error (f : Label n → E) (v : E) {d : ℝ}
    (h : ∀ s, ‖f s - v‖ ≤ d) : ‖((2:ℝ)^n)⁻¹ • (∑ s, f s) - v‖ ≤ d := by
  have hm : 0 < (2:ℝ)^n := by positivity
  have he : ((2:ℝ)^n)⁻¹ • ∑ s, (f s - v) = ((2:ℝ)^n)⁻¹ • (∑ s, f s) - v := by
    rw [sum_sub_distrib, sum_const, card_univ, label_card, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat,
      smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), inv_mul_le_iff₀ hm]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun s _ => h s)).trans_eq ?_)
  simp

end
end TruthMines.Results.JointParityBarrier
