module

public import TruthMines.Results.MetricVoting.GroupScores.Adjustment
public import TruthMines.Results.MetricVoting.GroupScores.Groups
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two ballot estimates for a benchmark

The same right hand side is used above and below the distance threshold.
Its average over voters is nonpositive for each fixed candidate group.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C]
  {f : Tables} {P : V → C → ℕ} {S : Finset C} {a : C}

def reference (p : Lottery C) (P : V → C → ℕ) (a : C) (v : V) : ℝ :=
  rank p.prob (P v) a

def Tables.charge (f : Tables) (p : Lottery C) (P : V → C → ℕ) (a : C) (δ : V → ℝ)
    (S : Finset C) (v : V) : ℝ :=
  let b := 1 - mass p.prob S
  (f.score p.prob (P v) S + f.term b (δ v) (reference p P a v)) / f.d b

variable {p : Lottery C} {δ : V → ℝ}

theorem charge_sum (hf : f.Checks) (hd : Adjustment f (reference p P a) δ)
    (hs : ∑ v, f.score p.prob (P v) S ≤ 0) : ∑ v, f.charge p P a δ S v ≤ 0 := by
  have hb := sub_nonneg.mpr (mass_le_one p S)
  have hb' := sub_le_self (1 : ℝ) (mass_nonneg p.nonneg S)
  have h := hd.total _ hb hb'
  have hpos := (hf.metric.mult _ hb hb').1
  simp only [Tables.charge, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  exact mul_nonpos_of_nonpos_of_nonneg (add_nonpos hs h) (inv_nonneg.mpr hpos.le)

theorem charge_first (hf : f.Checks) (hp : Valid P) (hd : Adjustment f (reference p P a) δ)
    (ha : a ∈ S) (v : V) :
    let q := left p.prob (P v) S
    q + f.potential (δ v) q - f.L ≤ f.charge p P a δ S v := by
  intro q
  let b := 1 - mass p.prob S
  have hb : 0 ≤ b := sub_nonneg.mpr (mass_le_one p S)
  have hb' : b ≤ 1 := sub_le_self _ (mass_nonneg p.nonneg _)
  have hq := left_nonneg p (P v) S
  have hqb := left_le p (P v) S
  have hqr : q ≤ reference p P a v := left_le_rank p (P v) ha
  have ht := term_lower hf hd v hb hb' hq hqr (rank_le p (P v) a)
  have hs := hf.metric.first q b hq hqb hb'
  obtain ⟨hpos, _, _, htd, _⟩ := hf.metric.mult b hb hb'
  have hδ := mul_le_mul_of_nonneg_right (hd.high v)
    (mul_nonneg (sub_nonneg.mpr htd) (le_max_right (f.A q) 0))
  apply (le_div_iff₀ hpos).mpr
  unfold Tables.potential
  have hh : f.packed q b 1 ≤ f.score p.prob (P v) S := first_le p (hp v).1 hf S
  linarith only [hs, ht, hδ, hh]

theorem charge_second (hf : f.Checks) (hp : Valid P) (hd : Adjustment f (reference p P a) δ)
    (v : V) (hzr : right p.prob (P v) S ≤ reference p P a v) :
    let q := left p.prob (P v) S
    let z := right p.prob (P v) S
    q + f.potential (δ v) q - f.potential (δ v) z ≤ f.charge p P a δ S v := by
  intro q z
  let b := 1 - mass p.prob S
  have hb : 0 ≤ b := sub_nonneg.mpr (mass_le_one p S)
  have hb' : b ≤ 1 := sub_le_self _ (mass_nonneg p.nonneg _)
  have hq : 0 ≤ q := left_nonneg p (P v) S
  have hqb : q ≤ b := left_le p (P v) S
  have hbz : b ≤ z := le_right p (P v) S
  have hz : z ≤ 1 := right_le_one p (P v) S
  have ht := term_lower hf hd v hb hb' (hb.trans hbz) hzr (rank_le p (P v) a)
  have hs := hf.metric.second q b z hq hqb hbz hz
  obtain ⟨hpos, _, htd, _, _, _, hsign⟩ := hf.metric.mult b hb hb'
  have h : f.d b * max (f.A q) 0 ≤ (f.d b + f.t b) * max (f.A z) 0 := by
    rcases le_total (f.A q) 0 with hn | hn
    · rw [max_eq_right hn, mul_zero]
      exact mul_nonneg (by linarith only [htd]) (le_max_right _ _)
    · have htz := hsign (hn.trans (hf.monoA hqb))
      exact mul_le_mul (le_add_of_nonneg_right htz)
        (max_le_max_right _ (hf.monoA (hqb.trans hbz))) (le_max_right _ _)
        (add_nonneg hpos.le htz)
  have hδ := mul_le_mul_of_nonneg_left h (hd.low v)
  have hh : f.packed q b z ≤ f.score p.prob (P v) S := packed_le p (hp v).1 hf S
  apply (le_div_iff₀ hpos).mpr
  unfold Tables.potential
  linarith only [hs, ht, hδ, hh]

end TruthMines.MetricVoting.GroupScores
