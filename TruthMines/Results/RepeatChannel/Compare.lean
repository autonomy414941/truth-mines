module

public import TruthMines.Results.RepeatChannel.CollapsePairs
public import TruthMines.Results.RepeatChannel.Collapsed

/-!
# From discounted pair comparison to a bound on every input word
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q J : ℕ} {r t d δ B : ℝ}

lemma near_compare {A D r t : ℝ}
    (h : ∀ i : ℕ, A*r^i ≤ D*d^i + t^i) (b : Option (Fin q)) (x : Word q) (i : ℕ) :
    A*r^i*near r b x ≤ D*d^i*near d b x + t^i*near t b x := by
  induction x generalizing i with
  | nil => simp [near]
  | cons a x ih =>
    have he := ih (i+1)
    simp only [pow_succ] at he
    rw [near, near, near]
    split <;> linarith only [he, h i]

lemma pairs_compare {A D r t : ℝ}
    (h : ∀ i : ℕ, A*r^i ≤ D*d^i + t^i) (x : Word q) :
    A*pairs r x ≤ D*pairs d x + pairs t x := by
  induction x with
  | nil => simp [pairs]
  | cons a x ih =>
    have he := near_compare h (some a) x 0
    simp only [pow_zero,mul_one,one_mul] at he
    rw [pairs, pairs, pairs]
    linarith only [ih,he]

/-- Scalar conditions independent of the blocklength. -/
structure Prices (q J : ℕ) (d δ B r t : ℝ) : Prop where
  alphabet : 2 ≤ q
  width : J ≤ q
  positive : 0 ≤ B
  half : 1/2 ≤ r
  short : r < 1
  longer : r ≤ t
  long : t < 1
  edits : 1 + moveCost t + tax J B r * moveCost r ≤ δ/2*log q
  discounts (i : ℕ) : (tax J B r + 2*reserve d)*(shift d r)^i ≤
      δ/2*log q*d^i + (shift d t)^i

namespace Prices

variable (H : Prices q J d δ B r t)

include H

lemma r_pos : 0 < r := lt_of_lt_of_le (by norm_num) H.half

lemma t_pos : 0 < t := H.r_pos.trans_le H.longer

lemma tax_nn : 0 ≤ tax J B r := by
  have := H.r_pos
  have := H.positive
  unfold tax
  positivity

lemma fee_lower : log q - 1 ≤ fee q J B t := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q from lt_of_lt_of_le (by norm_num) H.alphabet)
  have he : saving B * J / q ≤ 1 := by
    rw [div_le_iff₀ hqr, one_mul]
    exact (mul_le_of_le_one_left (by positivity) (saving_bounds H.positive).2).trans
      (by exact_mod_cast H.width)
  have ht := sub_pos.mpr H.long
  have hh : 0 ≤ spread t / q := by unfold spread; positivity
  unfold fee
  linarith only [he, hh]

lemma clean (hd' : d < 1) (y : Word q) :
    2*reserve d*pairs (1/2) y + (1-δ)*log q*dups y - pattern J B r t (collapse none y) ≤
    (y.length:ℝ)*fee q J B t + saving B/q * debt J ([] : Word q) +
      (tax J B r + 2*reserve d)*pairs r y - δ/2*log q*dups y - pairs t y := by
  have hc := (abs_le.mp (pairs_collapse H.t_pos.le H.long y)).1
  have hr := mul_le_mul_of_nonneg_left
    (abs_le.mp (pairs_collapse H.r_pos.le H.short y)).2 H.tax_nn
  have hm := mul_le_mul_of_nonneg_left (pairs_mono (by norm_num) H.half y)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (reserve_nn hd'))
  have hu := mul_le_mul_of_nonneg_right H.edits (dups_nonneg y)
  have hz := mul_le_mul_of_nonneg_right H.fee_lower (dups_nonneg y)
  have he := congrArg (· * fee q J B t) (size_runs y)
  have hs := mul_nonneg (div_nonneg (saving_bounds H.positive).1 (Nat.cast_nonneg q))
    (debt_nonneg J (collapse none y))
  unfold pattern
  linarith only [hc,hr,hm,hu,hz,he,hs]

lemma charge (hd : 0 < d) (hd' : d < 1) (x : Word q) :
    2*reserve d*avg d x (pairs (1/2)) + (1-δ)*log q*avg d x dups -
      avg d x (fun y => pattern J B r t (collapse none y)) ≤
    (1-d)*x.length*fee q J B t + saving B/q * debt J ([] : Word q) := by
  have hu := avg_le hd hd' x (fun y _ => H.clean hd' y)
  simp_rw [mul_comm (Nat.cast _ : ℝ) (fee q J B t)] at hu
  simp only [avg_sub,avg_add,avg_mul,avg_const,avg_length] at hu
  have he := mul_le_mul_of_nonneg_left (pairs_compare H.discounts x) (sq_nonneg (1-d))
  simp only [thin_pairs,thin_dups] at hu ⊢
  linarith only [hu, he]

end Prices

end

end TruthMines.Results.RepeatChannel
