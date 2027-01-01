module

public import TruthMines.Results.ContinuedFractions.Window
import Mathlib.Tactic.FinCases

/-!
# Height and size of the finite coefficient table
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter Matrix
open TruthMines.Core.Combinatorics.Words (Sampling)

private def BoundedHeight (M : ℕ → Mat ℚ) : Prop :=
  ∀ r s, LinearHeight fun n => M n r s

namespace BoundedHeight

variable {M N : ℕ → Mat ℚ} {u : ℕ → ℚ}

private theorem sub (h : BoundedHeight M) (g : BoundedHeight N) :
    BoundedHeight fun n => M n - N n := fun i j => (h i j).sub (g i j)

private theorem smul (hu : LinearHeight u) (h : BoundedHeight M) :
    BoundedHeight fun n => u n • M n := fun i j => hu.mul (h i j)

private theorem mul (h : BoundedHeight M) (g : BoundedHeight N) :
    BoundedHeight fun n => M n * N n := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((h i 0).mul (g 0 j)).add ((h i 1).mul (g 1 j))

private theorem det (h : BoundedHeight M) : LinearHeight fun n => (M n).det := by
  simp only [det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

private theorem adj (h : BoundedHeight M) : BoundedHeight fun n => (M n).adjugate := by
  intro i j
  simp only [adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  · exact h 0 0

end BoundedHeight

namespace Series

variable {d : ℕ → ℤ} {b H : ℕ} (hd : Alphabet d b) (J : Series d H)

include hd

private theorem norm_height : BoundedHeight fun n => (J n).N :=
  (TruthMines.ContinuedFractions.Alphabet.normalized_controlled hd) _ _ (fun n => (J n).upper)

private theorem piece_height (t : Part) : BoundedHeight fun n => (J n).piece t := by
  have hm : BoundedHeight fun n => (J n).run.period.full := by
    simp only [Jump.full]
    exact (TruthMines.ContinuedFractions.Alphabet.product_controlled hd) _ _ (fun n => (J n).run.upper)
  have ht : LinearHeight fun n => (J n).run.period.invDen := (traces hd J).controlled
  have hn := norm_height hd J
  have he := (hm.adj.mul hn).smul ht
  cases t with
  | fixed =>
    exact (hn.sub he).smul ((LinearHeight.const 1).sub
      (((LinearHeight.const 4).mul hm.det).mul ht.square))
  | first =>
    exact he.sub (hn.smul (((LinearHeight.const 2).mul hm.det).mul ht.square))
  | second => exact (hn.sub (he.smul (LinearHeight.const 2))).smul ht

def term (t : Part) (s : Slot) (n : ℕ) := (J n).entry (zoom n) t s

theorem term_controlled (t : Part) (s : Slot) : LinearHeight (term J t s) := by
  have hc : LinearHeight fun n => (J n).c := (TruthMines.ContinuedFractions.Alphabet.center_controlled hd) _
  have hc' : LinearHeight fun n => (J n).c' := (TruthMines.ContinuedFractions.Alphabet.center_controlled hd) _
  have hD : LinearHeight fun n => (J n).divisor :=
    (LinearHeight.const 1).add (((norm_height hd J) 0 1).mul hc')
  have hp := piece_height hd J t
  have hr (k : Fin 2) := (hp 1 k).sub (hc.mul (hp 0 k))
  cases s with
  | constant => exact (zoom_controlled.mul ((hr 0).add ((hr 1).mul hc'))).div hD
  | next => exact (hr 1).div hD
  | self =>
    exact (((LinearHeight.const t.weight).mul hD).sub ((hp 0 0).add ((hp 0 1).mul hc'))).div hD
  | both => exact ((hp 0 1).neg.div zoom_controlled).div hD

theorem term_small [Sampling] (t : Part) (s : Slot) :
    complexify (term J t s) ∈ growth (-1) := by
  refine ⟨60, by norm_num, Eventually.of_forall fun n => ?_⟩
  have h := (J n).entry_bound hd (zoom_ge n) ((TruthMines.ContinuedFractions.Alphabet.zoom_sq hd) _ _) t s
  have he : |(term J t s n : ℝ)| ≤ 60 / (two.step n : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    simpa [term, zoom] using h'
  rw [complexify_apply, Complex.norm_ratCast, scale, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact he.trans (div_le_div_of_nonneg_left (by norm_num) (scale_pos _ _) (two.step_ge n))

end Series
end TruthMines.ContinuedFractions
