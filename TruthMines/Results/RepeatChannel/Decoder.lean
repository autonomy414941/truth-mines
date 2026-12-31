module

public import TruthMines.Results.RepeatChannel.Weights

/-!
# A posterior test using just the sequence of run labels

Guess the flag and, on retention, guess whether the next label belongs to
the previous run. The two guesses need no genuine synchronization marks.
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q K : ℕ} {d : ℝ}

def readOne (b : Option (Fin q)) (a : Fin q) (s : ℝ) :=
  if b = some a then s else 0

def guess (K : ℕ) (d : ℝ) (b : Option (Fin q)) (w : Counters q) :
    Word q → Word q → ℝ
  | [], _ => 1
  | a::x, y =>
    d * (hidden K w a x * guess K d b (tick w) x y) +
    (1-d) * (choices K x *
      ((q:ℝ)⁻¹ * readOne b a (guess K d (some a) (setFor (tick w) a K) x y) +
       (1-(q:ℝ)⁻¹) * readOne y.head? a
         (guess K d (some a) (setFor (tick w) a K) x y.tail)))

lemma read_nn (b : Option (Fin q)) (a : Fin q) {s : ℝ} (h : 0 ≤ s) :
    0 ≤ readOne b a s := ite_nonneg h le_rfl

lemma inv_prob (hq : 2 ≤ q) : 0 < (q:ℝ)⁻¹ ∧ (q:ℝ)⁻¹ ≤ 1/2 := by
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨inv_pos.mpr (by linarith), by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hqr⟩

lemma guess_nn (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (K : ℕ)
    (b : Option (Fin q)) (w : Counters q) (x y : Word q) :
    0 ≤ guess K d b w x y := by
  obtain ⟨hu,hu'⟩ := inv_prob hq
  induction x generalizing b w y with
  | nil => exact zero_le_one
  | cons a x ih =>
    rw [guess]
    exact add_nonneg
      (mul_nonneg hd.le (mul_nonneg (hidden_nn ..) (ih _ _ _)))
      (mul_nonneg (sub_nonneg.mpr hd'.le)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg
          (mul_nonneg hu.le (read_nn _ _ (ih _ _ _)))
          (mul_nonneg (by linarith) (read_nn _ _ (ih _ _ _))))))

lemma read_total (hk : K < q) (n : ℕ) (b : Option (Fin q)) (f : Fin q → Word q → ℝ)
    (h : ∀ a, (draw hk n).E (f a) ≤ 1) :
    (draw hk n).E (fun x => ∑ a : Fin q, readOne b a (f a x)) ≤ 1 := by
  cases b with
  | none => simp [readOne]
  | some a => simpa [readOne] using h a

lemma local_budget (hq : 2 ≤ q) (hk : K < q) (hd : 0 < d) (hd' : d < 1)
    (b : Option (Fin q)) (w : Counters q) (x y : Word q) :
    ∑ a : Fin q, chance K a x * guess K d b w (a::x) y ≤
      d * guess K d b (tick w) x y + (1-d) *
        ((q:ℝ)⁻¹ * ∑ a : Fin q, readOne b a
            (guess K d (some a) (setFor (tick w) a K) x y) +
         (1-(q:ℝ)⁻¹) * ∑ a : Fin q, readOne y.head? a
            (guess K d (some a) (setFor (tick w) a K) x y.tail)) := by
  let c := guess K d b (tick w) x y
  let f (a : Fin q) := readOne b a (guess K d (some a) (setFor (tick w) a K) x y)
  let g (a : Fin q) := readOne y.head? a (guess K d (some a) (setFor (tick w) a K) x y.tail)
  have hc : 0 ≤ c := guess_nn hq hd hd' ..
  obtain ⟨hu,hu'⟩ := inv_prob hq
  have he (a : Fin q) :
      chance K a x * guess K d b w (a::x) y ≤
        d * (chance K a x * hidden K w a x) * c +
          (1-d)*((q:ℝ)⁻¹*f a + (1-(q:ℝ)⁻¹)*g a) := by
    have hf : 0 ≤ f a := read_nn _ _ (guess_nn hq hd hd' ..)
    have hg : 0 ≤ g a := read_nn _ _ (guess_nn hq hd hd' ..)
    have ht := mul_le_mul_of_nonneg_right (visible hk a x)
      (mul_nonneg (sub_nonneg.mpr hd'.le) (add_nonneg (mul_nonneg hu.le hf)
        (mul_nonneg (by linarith : 0 ≤ 1-(q:ℝ)⁻¹) hg)))
    rw [guess]
    unfold f g c at *
    linarith only [ht]
  apply (sum_le_sum (s := univ) (fun a _ => he a)).trans
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, sum_add_distrib,
    ← mul_sum, ← mul_sum]
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hd.le (hidden_total hk w x)) hc

theorem guess_budget (hq : 2 ≤ q) (hk : K < q) (hd : 0 < d) (hd' : d < 1)
    (n : ℕ) (b : Option (Fin q)) (w : Counters q) (y : Word q) :
    (draw hk n).E (fun x => guess K d b w x y) ≤ 1 := by
  induction n generalizing b w y with
  | zero => simp [draw_zero,guess]
  | succ n ih =>
    rw [draw_step]
    apply ((draw hk n).mono (fun x => local_budget hq hk hd hd' b w x y)).trans
    simp only [Experiment.add, Experiment.mul]
    have hb (i : Option (Fin q)) (z : Word q) := read_total hk n i
      (fun a x => guess K d (some a) (setFor (tick w) a K) x z)
      (fun a => ih (some a) (setFor (tick w) a K) z)
    obtain ⟨hu,hu'⟩ := inv_prob hq
    have he := add_le_add (mul_le_mul_of_nonneg_left (hb b y) hu.le)
      (mul_le_mul_of_nonneg_left (hb y.head? y.tail) (by linarith : 0 ≤ 1-(q:ℝ)⁻¹))
    linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd'.le),
      mul_le_mul_of_nonneg_left (ih b (tick w) y) hd.le]

end

end TruthMines.Results.RepeatChannel
