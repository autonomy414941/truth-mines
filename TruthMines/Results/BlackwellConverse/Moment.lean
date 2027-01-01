module

public import TruthMines.Results.BlackwellConverse.Loss
public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
import Mathlib.Tactic.GCongr

/-!
# An exponential moment on a product of message sets

Fix both input histories. The next bits are functions on two separate
finite sets. We charge for own-bit and output prediction at both ends.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Converse

open Finset Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History

variable {A B : Type}

def listen (p : Loss) (u v : Bool) : ℝ := if u then p.atBit v else 0

def localCost (w : ℝ) (p : Forecast) (u v : Bool) : ℝ :=
  w * p.own.atBit u + (1 - w) * listen p.recv u v

def cost (w : ℝ) (p q : Forecast) (u v : Bool) : ℝ := localCost w p u v + localCost w q v u

private theorem sum_local (s : Finset A) (t : Finset B) (u : A → Bool) (v : B → Bool)
    (w : ℝ) (p : Forecast) :
    (∑ a ∈ s, ∑ b ∈ t, localCost w p (u a) (v b)) =
      s.card * (t.card : ℝ) * charge w (freq s u) p (freq t v) := by
  rw [sum_bits s u (fun d ↦ ∑ b ∈ t, localCost w p d (v b)),
    sum_bits t v (localCost w p false), sum_bits t v (localCost w p true)]
  simp only [localCost, listen, Loss.atBit, Bool.false_eq_true, ite_false, ite_true,
    charge, Loss.mean]
  ring

private theorem local_range {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    {p : Forecast} (hp : p.Valid) (u v : Bool) :
    0 ≤ localCost w p u v ∧ localCost w p u v ≤ 8 := by
  have ha := hp.1.bounds u
  have hb : 0 ≤ listen p.recv u v ∧ listen p.recv u v ≤ 8 := by
    unfold listen
    split
    · exact hp.2.bounds v
    · norm_num
  have hm := sub_nonneg.mpr hw'
  unfold localCost
  refine ⟨add_nonneg (mul_nonneg hw ha.1) (mul_nonneg hm hb.1), ?_⟩
  linarith [mul_le_mul_of_nonneg_left ha.2 hw, mul_le_mul_of_nonneg_left hb.2 hm]

/-- Cumulant bound per use for the total loss. -/
def cumulant (cap δ : ℝ) : ℝ := δ * cap + (16 * δ)^2

private theorem smooth {δ z : ℝ} (hd : 0 ≤ δ) (hd' : 16 * δ ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 16) :
    exp (δ * z) ≤ 1 + (16 * δ)^2 + δ * z := by
  have hf : δ * z ≤ 16 * δ := by rw [mul_comm]; gcongr
  have hu : ‖δ * z‖ ≤ 16 * δ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd hz)]
    exact hf
  have he := (norm_exp_sub_one_sub_id_le (hu.trans hd')).trans
    (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  rw [Real.norm_eq_abs] at he
  linarith [le_abs_self (exp (δ * z) - 1 - δ * z)]

theorem moment_step {w cap δ : ℝ} (rule : Rule w cap)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hd : 0 ≤ δ) (hd' : 16 * δ ≤ 1)
    (s : Finset A) (t : Finset B) (u : A → Bool) (v : B → Bool) :
    (∑ a ∈ s, ∑ b ∈ t, exp (δ * cost w (rule.predict (freq s u))
      (rule.predict (freq t v)) (u a) (v b))) ≤ s.card * (t.card : ℝ) * exp (cumulant cap δ) := by
  let p := rule.predict (freq s u)
  let q := rule.predict (freq t v)
  have hp := rule.valid _ (freq_nonneg s u) (freq_le s u)
  have hq := rule.valid _ (freq_nonneg t v) (freq_le t v)
  have hb := rule.bound _ _ (freq_nonneg s u) (freq_le s u) (freq_nonneg t v) (freq_le t v)
  have hc : (∑ a ∈ s, ∑ b ∈ t, cost w p q (u a) (v b)) ≤ s.card * (t.card : ℝ) * cap := by
    simp only [cost, sum_add_distrib]
    rw [sum_local, sum_comm (s := s) (t := t), sum_local, mul_comm (t.card : ℝ), ← mul_add]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have he (a : A) (b : B) : exp (δ * cost w p q (u a) (v b)) ≤
      1 + (16 * δ)^2 + δ * cost w p q (u a) (v b) := by
    have h₁ := local_range hw hw' hp (u a) (v b)
    have h₂ := local_range hw hw' hq (v b) (u a)
    exact smooth hd hd' (add_nonneg h₁.1 h₂.1)
      ((add_le_add h₁.2 h₂.2).trans (by norm_num))
  apply (sum_le_sum (s := s) fun a _ ↦ sum_le_sum (s := t) fun b _ ↦ he a b).trans
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (cumulant cap δ)) (by positivity))
  unfold cumulant
  linarith only [mul_le_mul_of_nonneg_left hc hd]

end TruthMines.BMC.Converse
