module

public import TruthMines.Results.PadicDynamics.Affine
public import TruthMines.Core.Analysis.ExponentialGap

/-!
# Large states make every partial sum small

The relative contribution of each translation is exponentially small
when the current state is exponentially large. Over O(n) steps the
total still has an exponential gap. There is no condition on the sign
of the states or the sizes of the individual multipliers at this place.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.PadicDynamics

open Core Core.NumberTheory Arith Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.Analysis
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v w : Place K}
  {r t : ℤ → K} {d : ℕ → ℤ} {y : ℕ → K}

private theorem linear_exp {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * n ≤ exp (a * n) := by
  filter_upwards [eventually_le_scale (half_pos ha) (C / (a/2))] with n hn
  have hc := (div_le_iff₀ (half_pos ha)).mp hn
  apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)).trans
  rw [scale,mul_assoc]
  have hl := add_one_le_exp (a/2 * n)
  refine (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one) hl)
    (exp_pos _).le).trans ?_
  rw [← exp_add, show a/2 * n + a/2 * n = a * n by ring]

private theorem partial_bound (h : Orbit v r t d y) (i N : ℕ)
    {C E : ℝ} (hC : 0 ≤ C) (ht : ∀ i, w.abv (t (d i)) ≤ C)
    (hE : 0 < E) (hN : N * (2*C) ≤ E) (hy : ∀ k ≤ N, E ≤ w.abv (y (i+k))) :
    ∀ m ≤ N, E * w.abv (part r t d i m) ≤ m * (2*C) * w.abv (y i) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' := Nat.le_of_succ_le hm
    have ih' := ih hm'
    have hh : w.abv (part r t d i m) ≤ w.abv (y i) := by
      apply le_of_mul_le_mul_left _ hE
      exact ih'.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hm') (by positivity)).trans hN)
        (w.abv.nonneg _))
    have hb : E * w.abv (ratio r d i m) ≤ 2 * w.abv (y i) := by
      apply (mul_le_mul_of_nonneg_right (hy m hm') (w.abv.nonneg _)).trans
      rw [mul_comm,← map_mul,show ratio r d i m * y (i+m) = y i - part r t d i m by
        linear_combination -(h.read i m)]
      rw [sub_eq_add_neg]
      exact (w.abv.add_le ..).trans (by rw [w.abv.map_neg]; linarith only [hh])
    rw [part_last,Nat.cast_succ,add_mul,add_mul,one_mul]
    refine (mul_le_mul_of_nonneg_left (w.abv.add_le ..) hE.le).trans ?_
    rw [mul_add,map_mul,← mul_assoc E (w.abv _)]
    refine add_le_add ih' ((mul_le_mul hb (ht _) (w.abv.nonneg _) ?_).trans_eq (by ring))
    exact mul_nonneg (by norm_num) (w.abv.nonneg _)

variable [Sampling] {τ m : ℕ → ℕ}

/-- An interval of arbitrarily many scale lengths with uniformly large states. -/
def Large (w : Place K) (y : ℕ → K) (τ : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in along, ∀ i, τ n ≤ i → i ≤ τ n + L*n →
    exp (a*n) ≤ w.abv (y i)

theorem Large.nonzero (h : Large w y τ) : ∀ᶠ n in along, y (τ n) ≠ 0 := by
  obtain ⟨a,_,ha⟩ := h 0
  filter_upwards [ha] with n hn hz
  have hp := (exp_pos _).trans_le (hn _ le_rfl (Nat.le_add_right ..))
  rw [hz,map_zero] at hp
  exact lt_irrefl _ hp

theorem Large.gap (hy : Large w y τ) (h : Orbit v r t d y) {L : ℕ}
    (hm : ∀ᶠ n in along, m n ≤ L*n) :
    ExpGap w.abv along (fun n => part r t d (τ n) (m n)) (y ∘ τ) := by
  obtain ⟨a,ha,hh⟩ := hy L
  obtain ⟨C,hC,ht⟩ := TruthMines.Core.Combinatorics.Words.letter_bound h.finite (fun z => w.abv (t z))
  refine ⟨a/2, half_pos ha,?_⟩
  filter_upwards [hh,hm,(linear_exp (half_pos ha) (L * (2*C))).filter_mono along_le]
    with n hn hm' hl
  have hb : ((L*n : ℕ) : ℝ) * (2*C) ≤ exp (a/2*n) := by
    rw [Nat.cast_mul, mul_right_comm]
    exact hl
  have he := hb.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (half_le_self ha.le) (Nat.cast_nonneg _)))
  have hp := partial_bound h (τ n) (L*n) hC ht (exp_pos _) he
    (fun k hk => hn _ (Nat.le_add_right ..) (Nat.add_le_add_left hk _)) (m n) hm'
  apply le_of_mul_le_mul_left _ (exp_pos (a*n))
  rw [← mul_assoc (exp (a*n)) (exp _), ← exp_add, show a*n + -(a/2*n) = a/2*n by ring]
  exact hp.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hm') (by positivity)).trans hb)
    (w.abv.nonneg _))

end TruthMines.PadicDynamics
