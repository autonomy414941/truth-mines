module

public import TruthMines.Results.IsingGap.LinearPart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive endpoint responses in the weak background. The regularizing
parameter tends to zero after all estimates, so there is no assumption
that a particular site sees a nonzero slow-mode signal. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset Filter Topology
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

def response (J : Bonds V) (f : Obs V) (i j : V) :=
  pairing J f (spin j * (variance J i * diff i f))

variable [Nonempty V] {J : Bonds V} {f : Obs V}

private theorem translated_error (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    {e : ℝ} (he : 0 < e) (i j : V) :
    pairing J 1 1 * |response J f i j - leading f i * signal J f j| ≤
      7 / 25 * site J f e i * site J f e j := by
  obtain ⟨B, hB, h1⟩ := extend_weight hJ h (hf.site_pos hJ he) (hf.transport hJ h he)
  let W := fun S => B (S ∆ {j}) / B {j}
  have hw : Controlled J W := hB.translate j
  have hw0 : W ∅ = 1 := by
    change B (⊥ ∆ {j}) / B {j} = 1
    rw [bot_symmDiff, div_self (hB.pos _).ne']
  have hb (S : Finset V) : |pairing J (f * spin j) (word S)| ≤ B {j} * W S := by
    unfold W
    rw [← pair_mul, mul_comm (spin j), ← word_toggle, mul_div_cancel₀ _ (hB.pos _).ne']
    exact hf.moments hJ he hB (fun k => (h1 k).1) _
  have hh := dual_estimate hb (err J f i)
  have heq : pairing J (f * spin j) (err J f i) =
      response J f i j - leading f i * signal J f j := by
    rw [err, pair_sub, pair_scale, ← pair_mul, ← pair_mul, mul_one]
    rfl
  rw [heq] at hh
  refine (mul_le_mul_of_nonneg_left hh (partition_pos J).le).trans ?_
  linarith [mul_le_mul_of_nonneg_right (hf.uniform_error hJ h he hw hw0 i) (hB.pos {j}).le,
    mul_le_mul_of_nonneg_left (h1 j).2 (hf.site_pos hJ he i).le]

/-- At each endpoint individually the interaction response dominates
a product of equilibrium correlations. -/
theorem Slow.response_lower (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (i j : V) :
    signal J f i * signal J f j / 2 ≤ pairing J 1 1 * response J f i j := by
  have hh (e : ℝ) (he : 0 < e) :
      gap J * signal J f i * signal J f j - 12 / 25 * site J f e i * site J f e j ≤
        pairing J 1 1 * response J f i j := by
    have hb := translated_error hf hJ h he i j
    have hc := (abs_le.mp (hf.leading_error hJ h he i)).2
    have hs : signal J f j ≤ site J f e j := le_add_of_nonneg_right he.le
    linarith [mul_le_mul_of_nonneg_right hc (hf.signal_nonneg hJ j),
      mul_le_mul_of_nonneg_left hs (hf.site_pos hJ he i).le,
      mul_le_mul_of_nonneg_left (neg_le_abs (response J f i j - leading f i * signal J f j))
        (partition_pos J).le]
  have hc : Continuous (fun e => gap J * signal J f i * signal J f j -
      12 / 25 * site J f e i * site J f e j) := by unfold site; fun_prop
  have ht := le_of_tendsto ((hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto)
    (eventually_mem_nhdsWithin.mono fun e he => hh e he)
  have hr := hf.gap_bound hJ h
  simp only [site, add_zero] at ht
  linarith [mul_le_mul_of_nonneg_right (show (49 : ℝ) / 50 ≤ gap J by linarith)
    (mul_nonneg (hf.signal_nonneg hJ i) (hf.signal_nonneg hJ j))]

end TruthMines.Results.IsingGap
