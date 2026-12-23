module

public import TruthMines.OddRamifiedKugaSatake.Projection
public import TruthMines.OddRamifiedKugaSatake.Ambient
public import Mathlib.Analysis.Real.Cardinality

/-!
# Period lines avoiding all rational orthogonality conditions

Choose a slope outside the real quadratic field in the open interval
of positive directions. One axis is fixed. The other varies in the
plane spanned by the first and last coordinate vectors.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open scoped QuadraticAlgebra

/-- Slopes in every open subinterval which are not in the distinguished
real embedding of the field. -/
theorem slope_in {a b : ℝ} (h : a < b) :
    ∃ t ∈ Set.Ioo a b, t ∉ Set.range sigma := by
  let : Countable (E ℚ) := Function.Injective.countable
    (f := fun x : E ℚ => (x.re, x.im))
    (fun _ _ he => QuadraticAlgebra.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
  apply Set.not_subset.mp
  intro hs
  have hh := ((Set.countable_range sigma).mono hs).le_aleph0
  rw [Cardinal.mk_Ioo_real h] at hh
  exact Cardinal.aleph0_lt_continuum.not_ge hh

theorem slope_split {t : ℝ} (ht : t ∉ Set.range sigma) (x y : E ℚ)
    (h : sigma x + t * sigma y = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · exact ⟨sigma.injective (by simpa [hy] using h), hy⟩
  exfalso
  apply ht
  refine ⟨-x / y, ?_⟩
  rw [map_div₀, map_neg, div_eq_iff ((map_ne_zero_iff sigma sigma.injective).2 hy)]
  linear_combination -h

theorem sigma_positive {u : ℚ}
    (hp : ∃ a b : E ℚ, a ^ 2 + b ^ 2 = coefficient u) :
    0 < sigma (coefficient u) := by
  obtain ⟨a, b, he⟩ := hp
  have hn : sigma (coefficient u) ≠ 0 := (map_ne_zero_iff sigma sigma.injective).2
    (coefficient_ne_zero u)
  apply lt_of_le_of_ne _ hn.symm
  rw [← he, map_add, map_pow, map_pow]
  positivity

/-- The rational six-space. -/
abbrev Six := Fin 3 → E ℚ

def v₀ : Six := ![1, 0, 0]
def v₁ : Six := ![0, 1, 0]
def v₂ : Six := ![0, 0, 1]

/-- The trace form over the reals. -/
abbrev R (u : ℚ) := realForm (original (ternary u))

/-- A varying line in the distinguished real three-space. -/
def axis (t : ℝ) : Space Six := plus v₀ + t • plus v₂

theorem axis_eigen (t : ℝ) : action Six (axis t) = s • axis t := by
  rw [axis, map_add, map_smul, plus_eigen, plus_eigen, smul_add, smul_comm t]

theorem ternary_first (u : ℚ) (x : Six) :
    QuadraticMap.polar (ternary u) v₀ x = 2 * (root ℚ * x 0) := by
  simp only [QuadraticMap.polar, ternary_apply, Pi.add_apply]
  simp [v₀]
  ring

theorem ternary_second (u : ℚ) (x : Six) :
    QuadraticMap.polar (ternary u) v₁ x = 2 * ((root ℚ - 1) * x 1) := by
  simp only [QuadraticMap.polar, ternary_apply, Pi.add_apply]
  simp [v₁]
  ring

theorem ternary_last (u : ℚ) (x : Six) :
    QuadraticMap.polar (ternary u) v₂ x = -(2 * (coefficient u * x 2)) := by
  simp only [QuadraticMap.polar, ternary_apply, Pi.add_apply]
  simp [v₂]
  ring

theorem axis_value (u : ℚ) (t : ℝ) :
    R u (axis t) = 4 * (s - t ^ 2 * sigma (coefficient u)) := by
  rw [axis, QuadraticMap.map_add (R u), QuadraticMap.map_smul,
    QuadraticMap.polar_smul_right, R, plus_value, plus_value, plus_polar, ternary_first]
  simp [v₀, v₂, ternary_apply]
  ring

theorem fixed_value (u : ℚ) :
    R u (plus v₁) = 4 * (s - 1) := by
  rw [R, plus_value]
  simp [ternary_apply, v₁]

theorem cross_zero (u : ℚ) (t : ℝ) :
    QuadraticMap.polar (R u) (axis t) (plus v₁) = 0 := by
  rw [axis, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, R,
    plus_polar, plus_polar, ternary_first, ternary_last]
  simp [v₁]

end KS

end TruthMines.OddRamifiedKugaSatake
