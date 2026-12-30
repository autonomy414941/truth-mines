module

public import TruthMines.Results.SparseFractions.Tensor
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Roots
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Int

/-!
# Height cost of polynomial expressions in a prefix

All costs here are linear in the prefix length. The tensor order and
the polynomial are fixed before the prefix length varies.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset Real
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

variable {K I : Type} [Field K] [NumberField K] {u : ℕ → ℕ}

/-- A linear upper bound at the prefix through position `u n`. -/
def Cost (u : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ n, f n ≤ C * ((u n : ℝ) + 1)

namespace Cost

variable {f g : ℕ → ℝ}

theorem const (x : ℝ) : Cost u (fun _ => x) :=
  ⟨|x|,fun _ => (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg _)
    (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩

theorem mono (hf : Cost u f) (h : ∀ n, g n ≤ f n) : Cost u g := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C,fun n => (h n).trans (hC n)⟩

theorem add (hf : Cost u f) (hg : Cost u g) : Cost u (fun n => f n + g n) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  exact ⟨C+D,fun n => by rw [add_mul]; exact add_le_add (hC n) (hD n)⟩

theorem sum (s : Finset I) {v : ℕ → I → ℝ} (h : ∀ i, Cost u (fun n => v n i)) :
    Cost u (fun n => ∑ i ∈ s, v n i) := by
  choose C hC using h
  refine ⟨∑ i ∈ s, C i,fun n => ?_⟩
  rw [sum_mul]
  exact sum_le_sum fun i _ => hC i n

end Cost

def Fits (u : ℕ → ℕ) (y : ℕ → K) : Prop :=
  Cost u (fun n => height (y n))

namespace Fits

variable {x y : ℕ → K}

theorem const (a : K) : Fits u (fun _ => a) := Cost.const _

theorem mul (hx : Fits u x) (hy : Fits u y) : Fits u (fun n => x n * y n) :=
  (Cost.add hx hy).mono fun _ => height_mul_le _ _

theorem add (hx : Fits u x) (hy : Fits u y) : Fits u (fun n => x n + y n) :=
  ((Cost.const (log 2)).add (Cost.add hx hy)).mono fun _ => height_add_le _ _

theorem div (hx : Fits u x) (hy : Fits u y) : Fits u (fun n => x n / y n) :=
  (Cost.add hx hy).mono fun _ => height_div_le _ _

theorem sum (s : Finset I) {v : ℕ → I → K} (h : ∀ i, Fits u (fun n => v n i)) :
    Fits u (fun n => ∑ i ∈ s, v n i) :=
  ((Cost.const (log s.card)).add (Cost.sum s (v := fun n i => height (v n i)) h)).mono
    fun _ => height_sum_le _ _

theorem prod (s : Finset I) {v : ℕ → I → K} (h : ∀ i, Fits u (fun n => v n i)) :
    Fits u (fun n => ∏ i ∈ s, v n i) :=
  (Cost.sum s (v := fun n i => height (v n i)) h).mono fun _ => height_prod_le _ _

theorem linear [Fintype I] {Y : ℕ → Matrix I I K}
    (hy : ∀ i j, Fits u (fun n => Y n i j)) (f : Module.Dual K (Matrix I I K)) :
    Fits u (fun n => f (Y n)) := by
  have he (n : ℕ) : f (Y n) = ∑ i, ∑ j, Y n i j * f (Matrix.single i j 1) := by
    conv => lhs; rw [Matrix.matrix_eq_sum_single (Y n)]
    simp only [map_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simpa [Matrix.smul_single] using f.map_smul (Y n i j) (Matrix.single i j 1)
  simp_rw [he]
  apply sum
  intro i
  apply sum
  exact fun j => (hy i j).mul (const _)

theorem word_entry {d : ℕ → ℤ} {b : ℕ} (hd : Alphabet d b) (i j : Fin 2) :
    Fits u (fun n => (word d 0 (u n + 1) i j : K)) := by
  refine ⟨log ((b : ℝ)+1), fun n => ?_⟩
  dsimp only
  rw [height_intCast, Int.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hd.nonneg 0 (u n + 1) i j)]
  have hl := (hd.entry_le 0 (u n + 1) i j).trans (hd.upper _ _)
  have he : (word d 0 (u n + 1) i j : ℝ) ≤ ((b : ℝ)+1) ^ (u n + 1) := by
    exact_mod_cast hl
  have hb : (1 : ℝ) ≤ ((b : ℝ)+1) ^ (u n + 1) :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hg := log_le_log (show (0 : ℝ) < max 1 (word d 0 (u n + 1) i j : ℝ) by positivity)
    (max_le hb he)
  rwa [log_pow, Nat.cast_add, Nat.cast_one, mul_comm] at hg

end Fits

end TruthMines.SparseFractions
