module

public import TruthMines.Results.NikodymNeighborhoods.Scales

/-!
# Greedy selection of line increments

Each bit adds its increment if the new line is still to the left
of the base point. The approximation invariant only uses monotonicity
of the normalized increments there.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

open scoped Classical

namespace Greedy

def sweep (step : ℕ → Plane) (p l : Plane) : ℕ → Plane
  | 0 => l
  | i+1 =>
    let u := sweep step p l i
    let v := u + step i
    if eval v p.2 ≤ p.1 then v else u

lemma measurable {step : Plane → ℕ → Plane} (hs : ∀ i, Measurable (fun p => step p i))
    {l : Plane → Plane} (hl : Measurable l) (i : ℕ) :
    Measurable (fun p => sweep (step p) p (l p) i) := by
  induction i with
  | zero => simpa only [sweep] using hl
  | succ i ih =>
    simp only [sweep]
    apply Measurable.ite
    · apply measurableSet_le
      · unfold eval
        have := hs i
        fun_prop
      · exact measurable_fst
    · exact ih.add (hs i)
    · exact ih

variable {step : ℕ → Plane} {p l : Plane}

lemma eval_add (l r : Plane) (y : ℝ) : eval (l+r) y = eval l y + eval r y := by
  simp only [eval, Prod.fst_add, Prod.snd_add]
  ring

theorem approx {f : ℕ → ℝ} (hm : Monotone f)
    (hs : ∀ i, eval (step i) p.2 = dyad (i+1) * f i)
    (hl : 0 ≤ p.1 - eval l p.2 ∧ p.1 - eval l p.2 ≤ f 0) (i : ℕ) :
    0 ≤ p.1 - eval (sweep step p l i) p.2 ∧
    p.1 - eval (sweep step p l i) p.2 ≤ dyad i * f i := by
  induction i with
  | zero => simpa [sweep] using hl
  | succ i ih =>
    have H := mul_le_mul_of_nonneg_left (hm (Nat.le_succ i)) (dyad_pos i).le
    simp only [sweep,dyad_succ]
    split <;> rename_i he <;> simp only [eval_add,hs,dyad_succ] at he ⊢ <;>
      constructor <;> linarith only [ih.1,ih.2,H,he]

theorem slope {A : ℝ} (hA : 0 < A) (hs : ∀ i, |(step i).2| ≤ A * dyad (i+1))
    (p l : Plane) (i : ℕ) :
    |(sweep step p l i).2 - l.2| ≤ A * (1-dyad i) := by
  induction i with
  | zero => simp [sweep]
  | succ i ih =>
    have hh := hs i
    rw [abs_le,dyad_succ] at hh
    rw [abs_le] at ih
    simp only [sweep,abs_le,dyad_succ]
    have H := mul_pos hA (dyad_pos i)
    split
    · simp only [Prod.snd_add]
      constructor <;> linarith
    · constructor <;> linarith

def prefixes (S : Finset Plane) (step : ℕ → Plane) : ℕ → Finset Plane
  | 0 => S
  | i+1 =>
    let T := prefixes S step i
    T ∪ T.image (· + step i)

lemma count (S : Finset Plane) (step : ℕ → Plane) (i : ℕ) :
    (prefixes S step i).card ≤ S.card * 2^i := by
  induction i with
  | zero => simp [prefixes]
  | succ i ih =>
    rw [prefixes,pow_succ,← mul_assoc,mul_two]
    exact (Finset.card_union_le ..).trans (add_le_add ih (Finset.card_image_le.trans ih))

lemma mem {S : Finset Plane} (hl : l ∈ S) (step : ℕ → Plane) (p : Plane) (i : ℕ) :
    sweep step p l i ∈ prefixes S step i := by
  induction i with
  | zero => exact hl
  | succ i ih =>
    simp only [sweep,prefixes,Finset.mem_union]
    split
    · exact Or.inr (Finset.mem_image_of_mem _ ih)
    · exact Or.inl ih

lemma single_step (y : ℝ) (i : ℕ) :
    |eval (sweep step p l (i+1)) y - eval (sweep step p l i) y| ≤ |eval (step i) y| := by
  rw [sweep]
  split
  · rw [eval_add,add_sub_cancel_left]
  · simpa only [sub_self,abs_zero] using abs_nonneg (eval (step i) y)

theorem tail (p l : Plane) (y : ℝ) {i j : ℕ} (hij : i ≤ j)
    {A D : ℝ} (hA : 0 < A) {g : ℕ → ℝ}
    (hs : ∀ m ≥ i, |eval (step m) y| ≤ A * dyad (m+1) * g m)
    (hg : ∀ m ≥ i, g (m+1) ≤ g m + D) :
    |eval (sweep step p l j) y - eval (sweep step p l i) y| +
      A * dyad j * (g j + D) ≤ A * dyad i * (g i + D) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have H := abs_sub_le (eval (sweep step p l (j+1)) y)
      (eval (sweep step p l j) y) (eval (sweep step p l i) y)
    have h1 := (single_step (p := p) (l := l) y j).trans (hs j hj)
    rw [dyad_succ] at h1 ⊢
    linarith only [ih,H,h1,mul_le_mul_of_nonneg_left (hg j hj) (mul_pos hA (dyad_pos j)).le]

end Greedy

end TruthMines.Results.NikodymNeighborhoods
