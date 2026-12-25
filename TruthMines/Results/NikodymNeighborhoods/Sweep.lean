module

public import TruthMines.Results.NikodymNeighborhoods.Greedy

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

namespace TruthMines.Results.NikodymNeighborhoods

def meet (b : ℝ) (n i : ℕ) : ℝ := b + i/n

lemma meet_succ (b : ℝ) (n i : ℕ) : meet b n (i+1) = meet b n i + 1/n := by
  simp only [meet, Nat.cast_add, Nat.cast_one, add_div, add_assoc]

def increment (A b : ℝ) (n i : ℕ) : Plane :=
  (A * dyad (i+1) * meet b n i, -(A * dyad (i+1)))

lemma eval_step (A b : ℝ) (n i : ℕ) (l : Plane) (y : ℝ) :
    eval (l + increment A b n i) y = eval l y + A * dyad (i+1) * (meet b n i - y) := by
  simp only [eval, Prod.fst_add, Prod.snd_add, increment]
  ring

def sweep (A b : ℝ) (n : ℕ) (p l : Plane) := Greedy.sweep (increment A b n) p l

lemma sweep_measurable (A : ℝ) {b : Plane → ℝ} (hb : Measurable b)
    {l : Plane → Plane} (hl : Measurable l) (n i : ℕ) :
    Measurable (fun p => sweep A (b p) n p (l p) i) := by
  apply Greedy.measurable (step := fun p => increment A (b p) n) _ hl
  intro j
  unfold increment meet
  fun_prop

variable {A b : ℝ} {n : ℕ} {p l : Plane}

theorem sweep_approx (hA : 0 < A) (_hb : p.2 ≤ b)
    (hl : 0 ≤ p.1 - eval l p.2 ∧ p.1 - eval l p.2 ≤ A*(b-p.2)) (i : ℕ) :
    0 ≤ p.1 - eval (sweep A b n p l i) p.2 ∧
    p.1 - eval (sweep A b n p l i) p.2 ≤ A * dyad i * (meet b n i - p.2) := by
  have hm : Monotone (fun i => A * (meet b n i - p.2)) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [meet_succ]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (le_add_of_nonneg_right
      (by positivity : 0 ≤ (1:ℝ)/n)) le_rfl) hA.le
  rw [mul_comm A (dyad i),mul_assoc]
  refine Greedy.approx (step := increment A b n) (p := p) (l := l) hm ?_
    (by simpa [meet] using hl) i
  intro j
  simp only [eval,increment]
  ring

theorem sweep_slope (hA : 0 < A) (b : ℝ) (n : ℕ) (p l : Plane) (i : ℕ) :
    |(sweep A b n p l i).2 - l.2| ≤ A * (1-dyad i) := by
  apply Greedy.slope hA
  intro j
  simp only [increment,abs_neg,abs_of_pos (mul_pos hA (dyad_pos (j+1))),le_refl]

end TruthMines.Results.NikodymNeighborhoods
