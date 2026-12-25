module

public import TruthMines.Results.SimplexLatticeCoverings.Statement
import TruthMines.Results.SimplexLatticeCoverings.FiniteGroups
import TruthMines.Results.SimplexLatticeCoverings.Dimension4
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-!
# Proofs for Thinner Lattice Coverings by Simplices
-/

namespace TruthMines.Results.SimplexLatticeCoverings

public theorem lift_cover.{u} : Claim.lift_cover.{u} := by
  intro d G _ _ hd r g reach
  exact lift_cover_proof hd r g reach

public theorem bound_dim_4 : Claim.bound_dim_4 := by
  obtain ⟨hi, hg, hr⟩ := pentagonal_cover
  exact ⟨_, hi, hg, hr, by norm_num [density, hi, centroidDensity, Nat.factorial]⟩

public theorem bound_dim_5 : Claim.bound_dim_5 := by
  obtain ⟨L, hi, hg, hr⟩ := one_correction_cover (d := 5) (by decide)
  change L.index = 9072 at hi
  exact ⟨L, hi, hg, hr, by norm_num [density, hi, Nat.factorial]⟩

public theorem bound_dim_6 : Claim.bound_dim_6 := by
  obtain ⟨L, hi, hg, hr⟩ := one_correction_cover (d := 6) (by decide)
  change L.index = 134456 at hi
  exact ⟨L, hi, hg, hr, by norm_num [density, hi, Nat.factorial]⟩

private theorem radius_formula {d : ℕ} (hd : 0 < d) (r : ℕ) :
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

private theorem power_bound {d : ℕ} (hd : 5 ≤ d) :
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

public theorem improved_cover : Claim.improved_cover := by
  intro d hd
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

private def label {d n : ℕ} [NeZero n] (g : Fin d → ZMod n) (i : Option (Option (Fin d))) : ZMod n :=
  (i.toList.map (directions g)).sum

private theorem two_cover {d n : ℕ} [NeZero n] (hd : 0 < d) (g : Fin d → ZMod n)
    (h : ∀ a, ∃ i j, label g i + label g j = a) :
    ∃ L : AddSubgroup (Grid d), L.index = n * (d + 1) ^ (d - 1) ∧
      GridCover L (gridRadius d 2) ∧ SimplexCover L (gridRadius d 2 + d) := by
  rw [← ZMod.card n]
  apply lift_cover_proof hd 2 g
  intro a
  obtain ⟨i, j, he⟩ := h a
  refine ⟨i.toList ++ j.toList, ?_, ?_⟩
  · cases i <;> cases j <;> simp
  · rw [List.map_append, List.sum_append]
    exact he

private def labels8 : Fin 8 → ZMod 40 := ![21, 37, 31, 36, 34, 14, 28, 7]

private def labels12 : Fin 12 → ZMod 72 := ![27, 24, 49, 9, 15, 20, 4, 67, 68, 69, 37, 60]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
private theorem reach_dim_8 : ∀ a, ∃ i j, label labels8 i + label labels8 j = a := by
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
private theorem reach_dim_12 : ∀ a, ∃ i j, label labels12 i + label labels12 j = a := by
  decide +kernel

public theorem bound_dim_8 : Claim.bound_dim_8 := by
  obtain ⟨L, hi, hg, hr⟩ := two_cover (by decide) labels8 reach_dim_8
  change L.index = 191318760 at hi
  exact ⟨L, hi, hg, hr, by norm_num [density, hi, Nat.factorial]⟩

public theorem bound_dim_12 : Claim.bound_dim_12 := by
  obtain ⟨L, hi, hg, hr⟩ := two_cover (by decide) labels12 reach_dim_12
  change L.index = 129035548370664 at hi
  exact ⟨L, hi, hg, hr, by norm_num [density, hi, Nat.factorial]⟩

end TruthMines.Results.SimplexLatticeCoverings
