module

public import TruthMines.Results.HybridDensity.Average

/-! # The logarithmic scale shared by correlation and detection -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity

def width (a T : ℝ) : ℝ := a/2 * Real.log T

def length (a D T : ℝ) : ℕ := ⌈T^(D+a)⌉₊

def test (k : ℕ) (a D T : ℝ) : ℕ → ℝ :=
  averaged k (T^(a/2)) (T^D) (width a T)

variable {a D T v : ℝ}

theorem width_pos (ha : 0 < a) (hT : 2 ≤ T) : 0 < width a T :=
  mul_pos (by positivity) (Real.log_pos (by linarith))

theorem width_exp (a : ℝ) (hT : 0 < T) :
    Real.exp (width a T) = T^(a/2) := by
  rw [width,mul_comm,← Real.rpow_def_of_pos hT]

theorem scale_bounds (ha : 0 < a) (haD : a ≤ D) (hT : 2 ≤ T) :
    1 ≤ T^(a/2) ∧ T^(a/2) ≤ T^D ∧ T^D * Real.exp (width a T) ≤ T^(D+a) ∧
      T^(D+a) ≤ length a D T := by
  have ht : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  refine ⟨Real.one_le_rpow ht (by positivity),
    Real.rpow_le_rpow_of_exponent_le ht (by linarith), ?_, Nat.le_ceil _⟩
  rw [width_exp a ht0,← Real.rpow_add ht0]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)

theorem dilate_scales (ha : 0 < a) (haD : a ≤ D) (hT : 2 ≤ T)
    (hv : v ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ dilate (T^(a/2)) (width a T) v ∧
    dilate (T^(a/2)) (width a T) v ≤ T^a ∧
    T^D ≤ dilate (T^D) (width a T) v ∧
    dilate (T^D) (width a T) v ≤ T^(D+a) := by
  have ht : 0 < T := by linarith
  obtain ⟨h1,_,h3,_⟩ := scale_bounds ha haD hT
  obtain ⟨hX,hX'⟩ := dilate_range (by positivity : 0 < T^(a/2)) (width_pos ha hT) hv
  obtain ⟨hY,hY'⟩ := dilate_range (by positivity : 0 < T^D) (width_pos ha hT) hv
  rw [width_exp a ht,← Real.rpow_add ht, add_halves] at hX'
  exact ⟨h1.trans hX,hX',hY,hY'.trans h3⟩

theorem length_ge (ha : 0 < a) (haD : a ≤ D) (hT : 2 ≤ T) : 1 ≤ length a D T := by
  have h : (1:ℝ) ≤ length a D T :=
    (Real.one_le_rpow (by linarith : 1 ≤ T) (show 0 ≤ D+a by linarith)).trans (Nat.le_ceil _)
  exact_mod_cast h

theorem log_length_le (ha : 0 < a) (haD : a ≤ D) (hT : 2 ≤ T) :
    Real.log (length a D T) ≤ (D+a+1)*Real.log T := by
  have ht : 0 < T := by linarith
  have h1 := Real.one_le_rpow (by linarith : 1 ≤ T) (show 0 ≤ D+a by linarith)
  have hn : 0 < (length a D T:ℝ) := by exact_mod_cast length_ge ha haD hT
  rw [← Real.log_rpow ht (D+a+1)]
  apply Real.log_le_log hn
  rw [Real.rpow_add ht,Real.rpow_one]
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ T^(D+a))).le.trans ?_
  nlinarith

theorem test_bounds (k : ℕ) (ha : 0 < a) (haD : a ≤ D) (hT : 2 ≤ T) (n : ℕ) :
    0 ≤ test k a D T n ∧ test k a D T n ≤ 1 := by
  have ht : 0 < T := by linarith
  obtain ⟨_,hXY,_,_⟩ := scale_bounds ha haD hT
  exact ⟨averaged_nonneg _ (by positivity) hXY _ _, averaged_le_one _ (by positivity)
    (by positivity) _ _⟩

end TruthMines.Results.HybridDensity.LogFree
