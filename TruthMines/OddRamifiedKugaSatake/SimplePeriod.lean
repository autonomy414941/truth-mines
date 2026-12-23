module

public import TruthMines.OddRamifiedKugaSatake.Lines
public import TruthMines.OddRamifiedKugaSatake.Descent

/-!
# Nonempty period domains with no extra rational classes

The periods are not obtained by assuming an abstract Hodge structure
with prescribed endomorphisms. An explicit positive frame is given at
each admissible slope and has no nonzero rational orthogonal vector.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM

variable {u : ℚ} {t : ℝ}

/-- No rational classes of type (1,1) in the rational six-space. -/
def NoExtra (D : Period (ternary u)) : Prop :=
  ∀ x : Six, QuadraticMap.polar (R u) D.x (inc x) = 0 →
    QuadraticMap.polar (R u) D.y (inc x) = 0 → x = 0

theorem slope_orthogonal (u : ℚ) (ht : t ∉ Set.range sigma) (x : Six)
    (h₀ : QuadraticMap.polar (R u) (axis t) (inc x) = 0)
    (h₁ : QuadraticMap.polar (R u) (plus v₁) (inc x) = 0) : x = 0 := by
  rw [R, axis, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, plus_pairing,
    plus_pairing, smul_eq_mul] at h₀
  obtain ⟨a, c⟩ := slope_split ht (QuadraticMap.polar (ternary u) v₀ x)
    (QuadraticMap.polar (ternary u) v₂ x) (by linear_combination h₀ / 2)
  rw [R, plus_pairing] at h₁
  have b : QuadraticMap.polar (ternary u) v₁ x = 0 := sigma.injective
    (by rw [map_zero]; exact (mul_eq_zero.mp h₁).resolve_left two_ne_zero)
  rw [ternary_first] at a
  rw [ternary_second] at b
  rw [ternary_last] at c
  have hs : root ℚ ≠ 0 := fun e => s_ne (sigma_root.symm.trans (by rw [e, map_zero]))
  have hs' : root ℚ - 1 ≠ 0 := sub_ne_zero.mpr fun e =>
    sigma_one_lt.ne' (sigma_root.symm.trans (by rw [e, map_one]))
  funext i
  fin_cases i
  · simpa [hs] using a
  · simpa [hs'] using b
  · simpa [coefficient_ne_zero] using c

/-- Normalizing scalar for the varying direction. -/
def axScale (u : ℚ) (t : ℝ) := (Real.sqrt (R u (axis t)))⁻¹

/-- Normalizing scalar for the fixed direction. -/
def fixScale (u : ℚ) := (Real.sqrt (R u (plus v₁)))⁻¹

theorem fixed_pos (u : ℚ) : 0 < R u (plus v₁) := by
  rw [fixed_value]
  exact mul_pos (by norm_num) (sub_pos.mpr sigma_one_lt)

theorem normalize_value {x : Space Six} (h : 0 < R u x) :
    R u ((Real.sqrt (R u x))⁻¹ • x) = 1 := by
  rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, Real.sq_sqrt h.le,
    inv_mul_cancel₀ h.ne']

/-- Actual ordered orthonormal period frame on the given rational form. -/
def periodAt (u : ℚ) (t : ℝ) (h : 0 < R u (axis t)) : Period (ternary u) where
  x := axScale u t • axis t
  y := fixScale u • plus v₁
  first := normalize_value h
  second := normalize_value (fixed_pos u)
  perp := by
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, cross_zero,
      smul_zero, smul_zero]
  fixedX := by rw [map_smul, axis_eigen, smul_comm]
  fixedY := by rw [map_smul, plus_eigen, smul_comm]

theorem no_extra (h : 0 < R u (axis t)) (ht : t ∉ Set.range sigma) :
    NoExtra (periodAt u t h) := by
  intro x h₀ h₁
  apply slope_orthogonal u ht
  · change QuadraticMap.polar (R u) (axScale u t • axis t) (inc x) = 0 at h₀
    rw [QuadraticMap.polar_smul_left, smul_eq_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (inv_ne_zero (Real.sqrt_ne_zero'.mpr h))
  · change QuadraticMap.polar (R u) (fixScale u • plus v₁) (inc x) = 0 at h₁
    rw [QuadraticMap.polar_smul_left, smul_eq_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (inv_ne_zero (Real.sqrt_ne_zero'.mpr (fixed_pos u)))

/-- Choose a positive slope giving a period without extra rational classes. -/
theorem exists_slope (hc : 0 < sigma (coefficient u)) :
    ∃ t : ℝ, t ∉ Set.range sigma ∧ 0 < R u (axis t) := by
  obtain ⟨t, ⟨ht, h⟩, hn⟩ := slope_in (Real.sqrt_pos.mpr (div_pos s_pos hc))
  have he : t ^ 2 < s / sigma (coefficient u) := by
    rw [← Real.sq_sqrt (div_pos s_pos hc).le]
    exact sq_lt_sq' (by linarith only [ht, h]) h
  refine ⟨t, hn, ?_⟩
  rw [axis_value]
  exact mul_pos (by norm_num) (sub_pos.mpr ((lt_div_iff₀ hc).mp he))

end KS

end TruthMines.OddRamifiedKugaSatake
