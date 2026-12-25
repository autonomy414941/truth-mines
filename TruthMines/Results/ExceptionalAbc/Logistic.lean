module

public import TruthMines.Results.ExceptionalAbc.Blocks
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

/-!
# Discrete logistic blocks

For equally spaced quantiles `t` the width is proportional to
`1 / t + 1 / (1 - t)`. This is the derivative of the logistic quantile
function. With this choice the squares in the distance estimate cancel
one denominator. Summing the resulting harmonic terms yields a lower
bound of `s * exp (1 - ε)` on the single-coordinate partition sum at
scale `s`. All sums are finite.
-/

@[expose] public section

open Finset Real Filter
noncomputable section

namespace TruthMines.Results.ExceptionalAbc.Logistic

variable {d : ℕ} {b s ε : ℝ}

private def span (d : ℕ) (b : ℝ) : ℝ := d + 2 * b + 1

private def z (b : ℝ) (i : Fin d) : ℝ := b + i.val + 1

private def t (b : ℝ) (i : Fin d) : ℝ := z b i / span d b

private def width (b s : ℝ) (i : Fin d) : ℕ :=
  ⌈s * (1 / z b i + 1 / z b i.rev)⌉₊

private lemma span_pos (d : ℕ) (hb : 0 < b) : 0 < span d b := by
  unfold span
  positivity

private lemma z_pos (hb : 0 < b) (i : Fin d) : 0 < z b i := by
  unfold z
  positivity

private lemma z_add (b : ℝ) (i : Fin d) : z b i + z b i.rev = span d b := by
  unfold z span
  rw [Fin.val_rev, Nat.cast_sub i.isLt]
  push_cast
  ring

private lemma t_mem (hb : 0 < b) (i : Fin d) : t b i ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := span_pos d hb
  refine ⟨(div_pos (z_pos hb i) hp).le, (div_le_one hp).mpr ?_⟩
  linarith [z_add b i, z_pos hb i.rev]

private lemma width_pos (hb : 0 < b) (hs : 0 < s) (i : Fin d) : 0 < width b s i := by
  have := z_pos hb i
  have := z_pos hb i.rev
  apply Nat.ceil_pos.mpr
  positivity

private lemma width_sum (hb : 0 < b) (hs : 1 ≤ s) (hd : 3 * d ≤ s) :
    ∑ i : Fin d, (width b s i : ℝ) ≤ s ^ 2 := by
  have hs' : 0 < s := by linarith
  have le (i : Fin d) : 1 / z b i ≤ 1 := by
    apply (div_le_one (z_pos hb i)).mpr
    unfold z
    linarith [(Nat.cast_nonneg (α := ℝ) i.val)]
  calc
    _ ≤ ∑ _i : Fin d, 3 * s := by
      apply sum_le_sum
      intro i _
      have := z_pos hb i
      have := z_pos hb i.rev
      unfold width
      refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add (le i) (le i.rev)) hs'.le]
    _ ≤ s ^ 2 := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      nlinarith

private lemma log_step {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) ≤ log (u + 1) - log u := by
  rw [← log_div (by positivity) hu.ne']
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  field_simp
  linarith

private lemma harmonic_tail (hb : 0 < b) (j : Fin d) :
    ∑ k ∈ Ico j.val d, 1 / (b + (k : ℝ) + 1) ≤
      log (span d b) - log (z b j) + 1 / b := by
  have hbj : 0 < b + (j.val : ℝ) := by positivity
  calc
    _ ≤ ∑ k ∈ Ico j.val d, (log (b + ((k + 1 : ℕ) : ℝ)) - log (b + (k : ℝ))) := by
      apply sum_le_sum
      intro k _
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
        log_step (u := b + (k : ℝ)) (by positivity)
    _ = log (b + d) - log (b + j.val) :=
      sum_Ico_sub (fun k : ℕ => log (b + k)) j.isLt.le
    _ ≤ _ := by
      have h₁ : log (b + d) ≤ log (span d b) := by
        apply log_le_log (by positivity)
        unfold span
        linarith
      have h₂ : log (z b j) - log (b + j.val) ≤ 1 / b := by
        rw [← log_div (z_pos hb j).ne' hbj.ne']
        refine (log_le_sub_one_of_pos (div_pos (z_pos hb j) hbj)).trans ?_
        unfold z
        field_simp
        linarith [Nat.cast_nonneg (α := ℝ) j.val]
      linarith

private lemma term_le (hb : 0 < b) (hs : 0 < s) (i : Fin d) :
    (width b s i : ℝ) * (1 - t b i)^2 / s ≤
      1 / z b i - 1 / span d b + 1 / s := by
  have h₁ := z_pos hb i
  have h₂ := z_pos hb i.rev
  have hD := span_pos d hb
  have ht := t_mem hb i
  have ht' : (1 - t b i)^2 ≤ 1 := by nlinarith [ht.1, ht.2]
  calc
    _ ≤ (s * (1 / z b i + 1 / z b i.rev) + 1) * (1 - t b i)^2 / s := by
      gcongr
      exact (Nat.ceil_lt_add_one (by positivity)).le
    _ = (1 / z b i - 1 / span d b) + (1 - t b i)^2 / s := by
      unfold t
      rw [← z_add b i]
      field_simp
      ring
    _ ≤ _ := by gcongr

private def side (b s : ℝ) (j : Fin d) : ℝ :=
  ∑ i : Fin d, if j ≤ i then (width b s i : ℝ) * (1 - t b i)^2 else 0

private lemma side_le (hb : 0 < b) (hs : 0 < s) (j : Fin d) :
    side b s j / s ≤ log (span d b) - log (z b j) + 1 / b -
      ((d : ℝ) - j.val) / span d b + d / s := by
  have h : (range d).filter (fun k => j.val ≤ k) = Ico j.val d := by
    ext k
    simp [and_comm]
  unfold side
  rw [sum_div]
  calc
    _ ≤ ∑ i : Fin d, if j.val ≤ i.val then
        1 / (b + (i.val : ℝ) + 1) - 1 / span d b + 1 / s else 0 := by
      apply sum_le_sum
      intro i _
      change (if j.val ≤ i.val then _ else _) / _ ≤ _
      split <;> first | exact term_le hb hs i | simp
    _ = ∑ k ∈ Ico j.val d, (1 / (b + (k : ℝ) + 1) - 1 / span d b + 1 / s) := by
      rw [← h, sum_filter]
      exact Fin.sum_univ_eq_sum_range
        (fun k => if j.val ≤ k then 1 / (b + (k : ℝ) + 1) - 1 / span d b + 1 / s else 0) d
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, Nat.card_Ico,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub j.isLt.le]
      have h' : (0 : ℝ) ≤ j.val / s := by positivity
      rw [mul_one_div, mul_one_div, sub_div _ _ s]
      linarith only [harmonic_tail hb j, h']

private lemma price_eq (hb : 0 < b) (s : ℝ) (j : Fin d) :
    price (width b s) (t b) j = side b s j + side b s j.rev := by
  unfold price side
  congr 1
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  have e : 1 - t b i.rev = t b i := by
    have := span_pos d hb
    unfold t
    field_simp
    linarith [z_add b i]
  have hw : width b s i.rev = width b s i := by
    simp [width, add_comm]
  simp only [Fin.revPerm_apply, Fin.rev_le_rev, e, hw]

private lemma log_width (hb : 0 < b) (hs : 0 < s) (j : Fin d) :
    log s + log (span d b) - log (z b j) - log (z b j.rev) ≤ log (width b s j) := by
  have p := z_pos hb j
  have q := z_pos hb j.rev
  have r := span_pos d hb
  rw [← log_mul hs.ne' r.ne', ← log_div (by positivity) p.ne',
    ← log_div (by positivity) q.ne']
  apply log_le_log (by positivity)
  unfold width
  refine le_trans ?_ (Nat.le_ceil _)
  rw [← z_add b j]
  exact le_of_eq (by field_simp; ring)

private lemma price_bound (hb : 0 < b) (hs : 0 < s) (j : Fin d) :
    log s + 1 - (2 / b + (4 * b + 1) / d + 2 * d / s) +
      price (width b s) (t b) j / s ≤ log d + log (width b s j) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (Fin.pos j)
  have hD := span_pos d hb
  have h₁ : log (span d b) - log d ≤ (2 * b + 1) / d := by
    rw [← log_div hD.ne' hd.ne']
    refine (log_le_sub_one_of_pos (div_pos hD hd)).trans ?_
    unfold span
    field_simp
    linarith
  have h₂ : 1 - (((d : ℝ) - j.val) / span d b + ((d : ℝ) - j.rev.val) / span d b)
      ≤ 2 * b / d := by
    rw [Fin.val_rev, Nat.cast_sub j.isLt]
    push_cast
    apply le_trans (b := 2 * b / span d b)
    · apply le_of_eq
      field_simp
      unfold span
      ring
    · gcongr
      unfold span
      linarith
  rw [price_eq hb, add_div _ _ s]
  have h₃ : (4 * b + 1) / d = (2 * b + 1) / d + 2 * b / d := by ring
  rw [h₃, mul_div_assoc 2 (d : ℝ), show 2 / b = 1 / b + 1 / b by ring]
  linarith only [h₁, h₂, log_width hb hs j, side_le hb hs j, side_le hb hs j.rev]

private lemma partition (hb : 0 < b) (hs : 0 < s) (hd : 0 < d)
    (hε : 2 / b + (4 * b + 1) / d + 2 * d / s ≤ ε) :
    exp (log s + 1 - ε) ≤
      ∑ a : Letter (width b s : Fin d → ℕ), exp (-(price (width b s) (t b) a.1 / s)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ _j : Fin d, exp (log s + 1 - ε) / d := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      have hw : (0 : ℝ) < width b s j := by exact_mod_cast width_pos hb hs j
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      rw [div_le_iff₀ hd', ← exp_log hw, ← exp_log hd', ← exp_add, ← exp_add, exp_le_exp]
      linarith only [price_bound hb hs j, hε]

/-- At every sufficiently large scale we can charge one-sided distances
while retaining a partition sum of at least `s * exp (1 - ε)`. -/
theorem exists_blocks (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∃ (d : ℕ) (w : Fin d → ℕ) (t : Fin d → ℝ),
      (∀ j, 0 < w j) ∧ (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, (w j : ℝ)) ≤ s^2 ∧
      exp (log s + 1 - ε) ≤ ∑ a : Letter w, exp (-(price w t a.1 / s)) := by
  let b := 6 / ε
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨d, hd⟩ := exists_nat_gt (3 * (4 * b + 1) / ε)
  have hd' : (0 : ℝ) < d := lt_trans (by positivity) hd
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (3 * (d : ℝ)),
    eventually_ge_atTop (6 * d / ε)] with s h₁ h₂ h₃
  have hs : 0 < s := by linarith
  refine ⟨d, width b s, t b, width_pos hb hs, t_mem hb, width_sum hb h₁ h₂,
    partition hb hs (by exact_mod_cast hd') ?_⟩
  have hb₁ : 2 / b = ε / 3 := by unfold b; field_simp; ring
  have hd₁ : (4 * b + 1) / d ≤ ε / 3 := by
    rw [div_le_iff₀ hd']
    linarith [(div_lt_iff₀ hε).mp hd]
  have hs₁ : 2 * d / s ≤ ε / 3 := by
    rw [div_le_iff₀ hs]
    linarith [(div_le_iff₀ hε).mp h₃]
  linarith

end TruthMines.Results.ExceptionalAbc.Logistic
