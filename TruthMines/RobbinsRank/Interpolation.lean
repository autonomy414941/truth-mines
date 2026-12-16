module

public import TruthMines.RobbinsRank.Hinges

/-!
# Crossing earlier scores inside a quadrature interval

Condition on n points in the interval and sample their distances
independently on a finite uniform grid. A point contributes q at the
near end, and q minus one after it is crossed. The larger initial
contributions are crossed first. All sums here are unnormalized.
-/

@[expose] public section

namespace TruthMines.RobbinsRank

noncomputable section

open Finset

variable {ι : Type} [Fintype ι] {t x y R : ℝ}

def crosses (bit : Bool) : ℝ := if bit then 1 else 0

def sample (q : ι → ℝ) : ℕ → ℝ → ℝ
  | 0, x => hinge x
  | n+1, x => ∑ i, sample q n (x + q i)

lemma sum_blend (t : ℝ) (f g : ι → ℝ) :
    ∑ i, blend t (f i) (g i) = blend t (∑ i, f i) (∑ i, g i) := by
  simp only [blend, sum_add_distrib, mul_sum]

lemma sample_mono (q : ι → ℝ) (n : ℕ) (h : x ≤ y) :
    sample q n x ≤ sample q n y := by
  induction n generalizing x y with
  | zero => exact hinge_mono h
  | succ n ih =>
    rw [sample, sample]
    exact sum_le_sum fun i _ => ih (by linarith)

lemma sample_loss (q : ι → ℝ) (n : ℕ) (h : x ≤ y) :
    sample q n x - sample q n (x-1) ≤ sample q n y - sample q n (y-1) := by
  induction n generalizing x y with
  | zero => exact loss_mono h (by norm_num : (0 : ℝ) ≤ 1)
  | succ n ih =>
    simp only [sample, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
    exact ih (by linarith)

variable (q : ι → ℝ) (d : ι → Bool) (r : ℝ)
  (ht : 0 ≤ t) (ht' : t ≤ 1)
  (hc : ∀ i, if d i then r ≤ q i else q i ≤ r)
  (hm : ∑ _i : ι, t ≤ ∑ i, crosses (d i))

include ht ht' hc hm in
lemma one_crossing (n : ℕ) (x : ℝ) :
    (∑ i, sample q n (x + (q i - crosses (d i)))) ≤
    blend t (sample q (n+1) x) (sample q (n+1) (x-1)) := by
  let c := sample q n (x+r) - sample q n (x+r-1)
  have hp : 0 ≤ c := sub_nonneg.mpr (sample_mono _ _ (by linarith))
  have hi (i : ι) :
      sample q n (x + (q i - crosses (d i))) ≤
      blend t (sample q n (x + q i)) (sample q n (x - 1 + q i)) +
        (t - crosses (d i))*c := by
    have hu := hc i
    rw [sub_add_eq_add_sub, ← add_sub_assoc]
    unfold blend c
    cases he : d i
    · simp [he] at hu
      have hl := sample_loss q n (add_le_add_right hu x)
      simp only [crosses, Bool.false_eq_true, ite_false, sub_zero]
      linarith [mul_le_mul_of_nonneg_left hl ht]
    · simp [he] at hu
      have hl := sample_loss q n (add_le_add_right hu x)
      simp only [crosses, ite_true]
      linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht')]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => hi i)) ?_
  rw [sum_add_distrib, sum_blend, ← sum_mul, sum_sub_distrib, sample, sample]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hp)

include ht ht' hc hm in
lemma common_crossing (n : ℕ) (x : ℝ) :
    sample (fun i => q i - crosses (d i)) n x ≤
      blend t (sample q n x) (sample q n (x-n)) := by
  induction n generalizing x with
  | zero => simp [sample, blend]; ring_nf; exact le_rfl
  | succ n ih =>
    rw [sample]
    apply le_trans (sum_le_sum fun i _ => ih (x + (q i - crosses (d i))))
    rw [sum_blend]
    have h₁ := one_crossing q d r ht ht' hc hm n x
    have h₂ := one_crossing q d r ht ht' hc hm n (x-n)
    simp only [sub_add_eq_add_sub] at h₂
    apply le_trans (blend_mono ht ht' h₁ h₂)
    have h₃ := sample_loss q (n+1) (show x - n ≤ x by simp)
    rw [Nat.cast_succ, ← sub_sub]
    unfold blend
    linarith [mul_le_mul_of_nonneg_left h₃ (mul_nonneg ht (sub_nonneg.mpr ht'))]

lemma sample_chord (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hR : 0 ≤ R) (h : y - x ≤ R) (n : ℕ) (c : ℝ) (hn : 0 ≤ c) :
    blend t (sample q n (blend t x y)) (sample q n (blend t x y - c)) ≤
      blend t (sample q n x) (sample q n (y-c)) +
      (Fintype.card ι : ℝ)^n * (t*(1-t)*R) := by
  induction n generalizing x y with
    | zero => simpa [sample] using crossed_chord ht ht' hn hR h
    | succ n ih =>
      have hu (i : ι) := ih (x := x + q i) (y := y + q i) (by linarith)
      have := sum_le_sum (s := univ) (fun i _ => hu i)
      have he (i : ι) : blend t (x + q i) (y + q i) = blend t x y + q i := by
        unfold blend
        ring
      simp only [he, sum_blend, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
      simp only [sample, sub_add_eq_add_sub, pow_succ]
      convert this using 2
      ring

include ht ht' hc hm in
/-- The expected margin at fraction t is below the chord with an
error at most t(1−t)R if a crossing is possible. -/
theorem inside_panel (n : ℕ) {z : ℝ} (hz : z ≤ blend t x y)
    (hR : 0 ≤ R) (h : y-x ≤ R) :
    sample (fun i => q i - crosses (d i)) n z ≤
      blend t (sample q n x) (sample q n (y-n)) +
        (Fintype.card ι : ℝ)^n * (t*(1-t)*R) :=
  (sample_mono _ _ hz).trans
    ((common_crossing q d r ht ht' hc hm n _).trans
      (sample_chord q ht ht' hR h n n (Nat.cast_nonneg _)))

end

end TruthMines.RobbinsRank
