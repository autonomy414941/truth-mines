module

public import TruthMines.Results.BlackwellSharp.Offers

/-!
# Finite stopping guarantee

At each step retain above zero the current index entropy less a fixed
offset and the elapsed steps times the slack. A light step spends at most
the ticket cost less that slack. A heavy test stops with probability at
least q², releasing the fixed offset on that event. This covers both the
test and its slack.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel (ln2_pos)
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

def charge (q : ℝ) := q * log 2 + 10 * q^2

def offset (q : ℝ) (t : ℕ) := 2/q^2 + t * q^2

def value (q : ℝ) (t : ℕ) (x : ℝ) := max 0 ((x - offset q t) / charge q)

variable {q x : ℝ} {t : ℕ}

theorem charge_pos (hq : 0 < q) : 0 < charge q := by
  unfold charge
  have := ln2_pos
  positivity

theorem credit_nonneg (q : ℝ) (t : ℕ) (x : ℝ) : 0 ≤ value q t x := le_max_left _ _

theorem offset_pos (hq : 0 < q) (t : ℕ) : 0 < offset q t := by unfold offset; positivity

theorem offset_succ (q : ℝ) (t : ℕ) : offset q (t+1) = offset q t + q^2 := by
  unfold offset
  push_cast
  ring

theorem value_zero (hq : 0 < q) (h : x ≤ offset q t) : value q t x = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (charge_pos hq).le)

theorem value_le {y : ℝ} (hq : 0 < q) (hy : 0 ≤ y)
    (h : x - offset q t ≤ charge q * y) : value q t x ≤ y :=
  max_le hy ((div_le_iff₀ (charge_pos hq)).mpr (by rwa [mul_comm]))

theorem value_bound (hq : 0 < q) (t : ℕ) (x : ℝ) :
    x - offset q t ≤ charge q * value q t x := by
  rw [mul_comm]
  exact (div_le_iff₀ (charge_pos hq)).mp (le_max_right _ _)

variable {R J : Type} [Fintype R] [Nonempty R]

theorem light_bound {p : R → ℝ} (hq : 0 < q) (t : ℕ)
    (hp : x - (q * log 2 + 9 * q^2) ≤ avg p) :
    value q t x ≤ 1 + avg (fun r ↦ value q (t+1) (p r)) := by
  have hh := avg_mono (fun r ↦ value_bound hq (t+1) (p r))
  rw [avg_sub p (fun _ ↦ offset q _),avg_const,avg_const_mul,offset_succ] at hh
  apply value_le hq (add_nonneg zero_le_one (avg_nonneg fun _ ↦ credit_nonneg _ _ _))
  rw [mul_add,mul_one]
  unfold charge at *
  linarith

def test (j : R → J) (i : J) (r : R) := decide (j r = i)

omit [Nonempty R] in
theorem hit (j : R → J) (i : J) (r : R) (h : j r = i) :
    posterior j (test j i) (test j i r) = 0 := by
  have : Nonempty {w // test j i w = test j i r} := ⟨r,rfl⟩
  unfold posterior
  refine (H.inst _).trans (@H.const _ _ _ this (piece (test j i) (test j i r) j) ?_)
  have hh (w : {w // test j i w = test j i r}) : j w.val = i := by
    simpa [test,h] using w.property
  exact fun a b ↦ (hh a).trans (hh b).symm

theorem heavy_bound (j : R → J) (i : J) (t : ℕ) (hq : 0 < q) (hl : q ≤ 1/8)
    (hi : q^2 ≤ portion (fun r ↦ j r = i)) :
    value q t (H j) ≤ avg ((fun b ↦ value q (t+1) (posterior j (test j i) b)) ∘ test j i) := by
  let p := posterior j (test j i) ∘ test j i
  have hh (r : R) : p r - offset q (t+1) + offset q (t+1) * ind (j r = i) ≤
      charge q * value q (t+1) (p r) := by
    by_cases h : j r = i
    · have hp : p r = 0 := hit j i r h
      rw [hp,ind_true h,mul_one,sub_add_cancel]
      exact mul_nonneg (charge_pos hq).le (credit_nonneg _ _ _)
    · rw [ind_false h,mul_zero,add_zero]
      exact value_bound hq _ _
  have ha := avg_mono hh
  rw [avg_add,avg_sub p (fun _ ↦ offset q _),avg_const,avg_const_mul,avg_const_mul] at ha
  have hloss : H j - log 2 ≤ avg p := H.loss_bit j _
  have hbonus : 2 ≤ offset q (t+1) * portion (fun r ↦ j r = i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (offset_pos hq _).le)
    rw [offset,add_mul,div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  unfold portion at hbonus
  apply value_le hq (avg_nonneg fun _ ↦ credit_nonneg _ _ _)
  change _ ≤ charge q * avg (fun r ↦ value q (t+1) (p r))
  rw [offset_succ] at ha hbonus
  nlinarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end TruthMines.BMC.Corner.Sharp
