module

public import TruthMines.Green87LowerMeasure.Concentration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Cosine coefficients in Green–Sawhney (15.24), with a cutoff on the
depth of the minimum. The comparison principle permits signed test functions. -/

@[expose] public section

noncomputable section
namespace Green87
open Finset Real

def phase (k : ℤ) (x : ℝ) : ℝ := k * (2 * π * (log x / log 2))

def wave (c : ℝ) (k : ℤ) (i : ℕ) (a : List ℤ) : ℝ :=
  renew (i-a.length) * tau a ^ c * cos (phase k (tau a))

/-- The sum from (15.24) through minimum -M, divided by h'(0), on a cosine. -/
def coeff (c : ℝ) (L M : ℕ) (k : ℤ) : ℝ :=
  ∑ m ∈ range (M+1), killed m (wave c k) L 0 (m == 0) []

variable {α : Type*}

private lemma draws_compare (s : Finset α) (v : ℝ)
    (f : List ℤ → ℝ) (g : α → List ℤ → ℝ)
    (h : ∀ a, v * f a ≤ ∑ u ∈ s, g u a) (i j : ℕ) (a : List ℤ) :
    v * draws i f j a ≤ ∑ u ∈ s, draws i (g u) j a := by
  induction j generalizing a with
  | zero => simpa [draws] using h a
  | succ j ih =>
    simp only [draws, Finset.mul_sum]
    rw [sum_comm (s := s)]
    apply sum_le_sum
    intro k _
    rw [mul_left_comm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _) (atom_nonneg ..)

lemma killed_compare (s : Finset α) (v : ℝ)
    (f : ℕ → List ℤ → ℝ) (g : α → ℕ → List ℤ → ℝ)
    (h : ∀ i a, v * f i a ≤ ∑ u ∈ s, g u i a)
    (m L i : ℕ) (hit : Bool) (a : List ℤ) :
    v * killed m f L i hit a ≤ ∑ u ∈ s, killed m (g u) L i hit a := by
  induction L generalizing i hit a with
  | zero =>
    cases hit
    · simp [killed]
    · simpa [killed] using h (m+i) a
  | succ L ih =>
    simp only [killed, ← mul_div_assoc, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    rw [Finset.mul_sum, sum_comm (s := s)]
    apply sum_le_sum
    intro j _
    rw [← mul_div_assoc, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact draws_compare s v _ (fun u => killed m (g u) L (i+1) _) (ih _ _) i j a

lemma wave_weight_nonneg (c : ℝ) (i : ℕ) (a : List ℤ) :
    0 ≤ renew (i-a.length) * tau a ^ c := by
  have hh : 0 ≤ renew (i-a.length) := le_trans (by positivity) (renew_lower _)
  have ht : 0 ≤ tau a := by unfold tau; positivity
  positivity

lemma coeff_le_zero_mode (c : ℝ) (L M : ℕ) (k : ℤ) :
    coeff c L M k ≤ coeff c L M 0 := by
  apply sum_le_sum
  intro m _
  have h (i : ℕ) (a : List ℤ) :
      1 * wave c k i a ≤ ∑ _u ∈ ({()} : Finset Unit), wave c 0 i a := by
    simp only [one_mul, wave, sum_singleton, show phase 0 (tau a) = 0 by simp [phase],
      Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (wave_weight_nonneg ..) (cos_le_one _)
  simpa only [one_mul, sum_singleton] using
    killed_compare {()} 1 (wave c k) (fun _ => wave c 0) h m L 0 (m == 0) []

end Green87
