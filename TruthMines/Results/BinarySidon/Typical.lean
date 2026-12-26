module

public import TruthMines.Results.BinarySidon.ProductLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Concentration and counting of words of typical information
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Filter

variable {p : ℝ} {n : ℕ}

def tol : ℝ := 0.00000001

theorem tol_pos : 0 < tol := by norm_num [tol]

def typical (p : ℝ) {n : ℕ} (x : Word n) : Prop := |centered p x| ≤ n * tol

def mask {ι : Type} (f : ι → Prop) (i : ι) : ℝ := if f i then 1 else 0

def loss (p : ℝ) {n : ℕ} (f : Word n → Prop) : ℝ :=
  ∑ x, if f x then 0 else prob p x

theorem typical_shuffle (p : ℝ) (σ : Reorder n) (x : Word n) :
    typical p (shuffle σ x) ↔ typical p x := by simp [typical, centered, prob_shuffle]

theorem typical_bounds (hp : p ∈ Set.Ioo (0:ℝ) 1) {x : Word n} (hx : typical p x) :
    exp (-(n:ℝ) * (binEntropy p + tol)) ≤ prob p x ∧
    prob p x ≤ exp (-(n:ℝ) * (binEntropy p - tol)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  unfold centered at hl hu
  rw [← Real.le_log_iff_exp_le (prob_pos hp x), ← Real.log_le_iff_le_exp (prob_pos hp x)]
  constructor <;> linarith

theorem typical_count (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ((univ.filter (typical p : Word n → Prop)).card : ℝ) ≤
      exp (n * (binEntropy p + tol)) := by
  let S := univ.filter (typical p : Word n → Prop)
  have he : (S.card : ℝ) * exp (-(n:ℝ) * (binEntropy p + tol)) ≤ 1 := by
    calc
      _ = ∑ _x ∈ S, exp (-(n:ℝ) * (binEntropy p + tol)) := by simp
      _ ≤ ∑ x ∈ S, prob p x := sum_le_sum fun _ hx ↦ (typical_bounds hp (mem_filter.mp hx).2).1
      _ ≤ ∑ x : Word n, prob p x := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun x _ _ ↦ (prob_pos hp x).le)
      _ = _ := prob_total p n
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at he
  exact he

theorem loss_bound (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    loss p (typical p : Word n → Prop) * (n * tol)^2 ≤ n * variance p := by
  rw [loss, sum_mul, ← centered_square hp]
  apply sum_le_sum
  intro x _
  split
  · rw [zero_mul]
    exact mul_nonneg (prob_pos hp x).le (sq_nonneg _)
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (prob_pos hp x).le
    have hu : (n:ℝ) * tol ≤ |centered p x| := (lt_of_not_ge h).le
    simpa using pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) tol_pos.le) hu 2

theorem loss_small (hp : p ∈ Set.Ioo (0:ℝ) 1) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, loss p (typical p : Word n → Prop) ≤ a := by
  have ht := tol_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (variance p / (a * tol^2))), eventually_gt_atTop 0] with n hn hn'
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  have he := (div_le_iff₀ (by positivity : 0 < a * tol^2)).mp hn
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mul_pos hn0 ht))
  refine (loss_bound hp n).trans ?_
  exact (mul_le_mul_of_nonneg_left he hn0.le).trans_eq (by ring)

theorem exponential_decay (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^k * exp (-(n:ℝ)*a) ≤ b := by
  have hh : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a ha).comp hh).mul_const (exp a)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds hb)] with n hn
  simp only [comp_apply, rpow_natCast, mul_assoc, ← exp_add] at hn
  rw [show -(n:ℝ) * a = -a * ((n:ℝ)+1) + a by ring]
  exact le_of_lt hn

end TruthMines.Results.BinarySidon
