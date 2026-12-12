import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import TruthMines.SimplexLatticeCoverings.FiniteGroups
import TruthMines.SimplexLatticeCoverings.Four

/-!
# Density bounds for lattice coverings of a simplex

We use the ratio of simplex volume to covolume. All lattices exhibited
below have positive finite index in the integer grid. The comparison is
with the explicit centroid construction of Dougherty and Faber.
-/

namespace TruthMines.SimplexLatticeCoverings

variable {d : ℕ}

/-- The standard simplex volume / index expression for a full-rank grid lattice. -/
noncomputable def density (L : AddSubgroup (Grid d)) (R : ℤ) : ℝ :=
  (R : ℝ) ^ d / ((d.factorial : ℝ) * L.index)

/-- Density of the centroid construction, the reciprocal of its efficiency. -/
noncomputable def centroidDensity (d : ℕ) : ℝ :=
  ((d : ℝ) + 1) * (d : ℝ) ^ d / (2 ^ d * (d.factorial : ℝ))

theorem four_bound :
    ∃ L : AddSubgroup (Grid 4), L.index = 2255 ∧ GridCover L 16 ∧ SimplexCover L 20 ∧
      density L 20 = 4000 / 1353 ∧ density L 20 < 3 ∧ density L 20 < centroidDensity 4 := by
  obtain ⟨hi, hg, hr⟩ := pentagonal_cover
  exact ⟨_, hi, hg, hr, by norm_num [density, hi, centroidDensity, Nat.factorial]⟩

theorem five_bound :
    ∃ L : AddSubgroup (Grid 5), L.index = 9072 ∧ GridCover L 16 ∧ SimplexCover L 21 ∧
      density L 21 = 2401 / 640 := by
  obtain ⟨L, hi, hg, hr⟩ := one_correction_cover (d := 5) (by decide)
  change L.index = 9072 at hi
  exact ⟨L, hi, hg, hr, by norm_num [density, hi, Nat.factorial]⟩

theorem six_bound :
    ∃ L : AddSubgroup (Grid 6), L.index = 134456 ∧ GridCover L 22 ∧ SimplexCover L 28 ∧
      density L 28 = 224 / 45 := by
  obtain ⟨L, hi, hg, hr⟩ := one_correction_cover (d := 6) (by decide)
  change L.index = 134456 at hi
  exact ⟨L, hi, hg, hr, by norm_num [density, hi, Nat.factorial]⟩

theorem radius_formula (hd : 0 < d) (r : ℕ) :
    ((gridRadius d r + d : ℤ) : ℝ) = ((d : ℝ) + 1) * ((d : ℝ) + 2 * (r : ℝ)) / 2 := by
  have he := Finset.sum_range_id_mul_two d
  rw [Finset.sum_range_id] at he
  have h : ((↑(d * (d - 1) / 2 : ℕ) : ℝ) * 2) = (d : ℝ) * ↑(d - 1 : ℕ) := by
    exact_mod_cast he
  rw [Nat.cast_sub hd, Nat.cast_one] at h
  unfold gridRadius
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  linarith

private theorem order_pos (d : ℕ) : 0 < quotientOrder d := by
  unfold quotientOrder
  split <;> omega

private theorem power_bound (hd : 5 ≤ d) :
    ((d : ℝ) + 2) ^ d < (quotientOrder d : ℝ) * (d : ℝ) ^ d := by
  by_cases h : d = 5
  · subst d
    norm_num [quotientOrder]
  have hq : (8 : ℝ) ≤ quotientOrder d := by
    have h' : 8 ≤ quotientOrder d := by unfold quotientOrder; split <;> omega
    exact_mod_cast h'
  have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [← div_lt_iff₀ (pow_pos hp d), ← div_pow, add_div, div_self hp.ne', add_comm]
  calc
    _ ≤ Real.exp (2 / d) ^ d :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp 2 := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne']
    _ < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    _ ≤ _ := hq

/-- An explicit covering strictly improving the centroid construction
in every dimension at least five. -/
theorem improved_cover (hd : 5 ≤ d) :
    ∃ L : AddSubgroup (Grid d), L.index = quotientOrder d * (d + 1) ^ (d - 1) ∧
      GridCover L (gridRadius d 1) ∧ SimplexCover L (gridRadius d 1 + d) ∧
      density L (gridRadius d 1 + d) =
        ((d : ℝ) + 1) * ((d : ℝ) + 2) ^ d / (2 ^ d * (d.factorial : ℝ) * quotientOrder d) ∧
      density L (gridRadius d 1 + d) < centroidDensity d := by
  have hp : 0 < d := by omega
  have hq : (0 : ℝ) < quotientOrder d := by exact_mod_cast order_pos d
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  obtain ⟨L, hi, hg, hr⟩ := one_correction_cover hp
  refine ⟨L, hi, hg, hr, ?_⟩
  have he : density L (gridRadius d 1 + d) =
      ((d : ℝ) + 1) * ((d : ℝ) + 2) ^ d / (2 ^ d * (d.factorial : ℝ) * quotientOrder d) := by
    rw [density, hi, radius_formula hp, Nat.cast_one, mul_one, div_pow, mul_pow]
    push_cast
    rw [show ((d : ℝ) + 1) ^ d = ((d : ℝ) + 1) ^ (d - 1) * ((d : ℝ) + 1) by
      rw [← pow_succ, Nat.sub_add_cancel hp]]
    field_simp
  refine ⟨he, ?_⟩
  rw [he, centroidDensity, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := mul_lt_mul_of_pos_left (power_bound hd)
    (by positivity : 0 < ((d : ℝ) + 1) * (2 ^ d * (d.factorial : ℝ)))
  linarith

end TruthMines.SimplexLatticeCoverings
