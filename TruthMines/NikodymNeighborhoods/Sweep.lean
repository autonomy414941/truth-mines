module

public import TruthMines.NikodymNeighborhoods.Scales

/-!
# A finite sweep of meeting heights

At a binary choice the two candidate lines intersect at a prescribed
height. These heights move upwards, which ensures that every base
point below the sweep can still be approximated greedily.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.NikodymNeighborhoods

def meet (b : ℝ) (n i : ℕ) : ℝ := b + i/n

lemma meet_succ (b : ℝ) (n i : ℕ) : meet b n (i+1) = meet b n i + 1/n := by
  simp only [meet, Nat.cast_add, Nat.cast_one, add_div, add_assoc]

def increment (A b : ℝ) (n i : ℕ) : Plane :=
  (A * dyad (i+1) * meet b n i, -(A * dyad (i+1)))

lemma eval_step (A b : ℝ) (n i : ℕ) (l : Plane) (y : ℝ) :
    eval (l + increment A b n i) y = eval l y + A * dyad (i+1) * (meet b n i - y) := by
  simp only [eval, Prod.fst_add, Prod.snd_add, increment]
  ring

def sweep (A b : ℝ) (n : ℕ) (p l : Plane) : ℕ → Plane
  | 0 => l
  | i+1 =>
    let u := sweep A b n p l i
    let v := u + increment A b n i
    if eval v p.2 ≤ p.1 then v else u

lemma sweep_measurable (A : ℝ) {b : Plane → ℝ} (hb : Measurable b)
    {l : Plane → Plane} (hl : Measurable l) (n i : ℕ) :
    Measurable (fun p => sweep A (b p) n p (l p) i) := by
  induction i with
  | zero => simpa only [sweep] using hl
  | succ i ih =>
    simp only [sweep]
    apply Measurable.ite
    · apply measurableSet_le
      · unfold eval increment meet
        fun_prop
      · exact measurable_fst
    · unfold increment meet
      fun_prop
    · exact ih

variable {A b : ℝ} {n : ℕ} {p l : Plane}

theorem sweep_approx (hA : 0 < A) (hb : p.2 ≤ b)
    (hl : 0 ≤ p.1 - eval l p.2 ∧ p.1 - eval l p.2 ≤ A*(b-p.2)) (i : ℕ) :
    0 ≤ p.1 - eval (sweep A b n p l i) p.2 ∧
    p.1 - eval (sweep A b n p l i) p.2 ≤ A * dyad i * (meet b n i - p.2) := by
  induction i with
  | zero => simpa [sweep, meet] using hl
  | succ i ih =>
    have hm : 0 ≤ meet b n i - p.2 :=
      sub_nonneg.mpr (hb.trans (le_add_of_nonneg_right (by positivity)))
    have hd := dyad_pos i
    have H := mul_nonneg (show 0 ≤ A * dyad i by positivity) (show (0:ℝ) ≤ 1/n by positivity)
    simp only [sweep, meet_succ, dyad_succ]
    split <;> rename_i he <;> simp only [eval_step, dyad_succ] at he ⊢ <;>
      constructor <;> linarith only [ih.1, ih.2, H, he]

theorem sweep_slope (hA : 0 < A) (b : ℝ) (n : ℕ) (p l : Plane) (i : ℕ) :
    |(sweep A b n p l i).2 - l.2| ≤ A * (1-dyad i) := by
  induction i with
  | zero => simp [sweep]
  | succ i ih =>
    rw [abs_le] at ih
    simp only [sweep, abs_le, increment, dyad_succ]
    have H := mul_pos hA (dyad_pos i)
    split
    · simp only [Prod.snd_add]
      constructor <;> linarith
    · constructor <;> linarith

end TruthMines.NikodymNeighborhoods
