module

public import TruthMines.Results.StationaryDivergence.GraphBalance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Square completions for the horizontal trace equation at arbitrary critical values. -/
@[expose] public noncomputable section
namespace TruthMines.Results.StationaryDivergence

namespace Critical

/-- Half of the transverse part of F:F + k H:H at dp = 0.
The variable t is N², k is exp(2p), u is dN/N³ and l is N E. -/
def transverse (t k u l : ℝ) : ℝ :=
  (l - k * u) ^ 2 * t / ((1 - t) * (k - t)) - l ^ 2 / t +
    k * ((t ^ 2 * u - l) ^ 2 / (t * (1 - t) * (k - t)) - t * u ^ 2)

/-- Longitudinal coefficient including the constrained trace on the three-plane.
The remaining transverse trace-free and skew norms are separate positive terms. -/
def longitudinal (t k : ℝ) : ℝ :=
  -2 * k ^ 2 / t + k * (((t ^ 2 - k) ^ 2 +
    ((1 - t) * (k - t) - t ^ 2 + k) ^ 2 / 3) / (t * (1 - t) * (k - t)) -
    2 * t + (1 - t) * (k - t) / t)

variable {t k : ℝ}

theorem transverse_eq (ht : 0 < t) (ha : t < 1) (hk : t < k) (u l : ℝ) :
    transverse t k u l =
    (((k + 1) * l - 2 * k * t * u) ^ 2 + k * t ^ 2 * u ^ 2 * (k - 1) ^ 2) /
      ((1 + k) * (1 - t) * (k - t)) := by
  have hk' := ht.trans hk
  have h1 := sub_pos.mpr ha
  have h2 := sub_pos.mpr hk
  unfold transverse
  field_simp
  ring

theorem longitudinal_eq (ht : 0 < t) (ha : t < 1) (hk : t < k) :
    longitudinal t k =
    k * ((2 * t - k * (1 + t)) ^ 2 + 3 * k ^ 2 * (1 - t) ^ 2) /
      (3 * t * (1 - t) * (k - t)) := by
  have h1 := sub_pos.mpr ha
  have h2 := sub_pos.mpr hk
  unfold longitudinal
  field_simp
  ring

/-- Both signs hold at every level, including k = 1. -/
theorem signs (ht : 0 < t) (ha : t < 1) (hk : t < k) :
    0 < longitudinal t k ∧ ∀ u l, 0 ≤ transverse t k u l := by
  have hk' := ht.trans hk
  have h1 := sub_pos.mpr ha
  have h2 := sub_pos.mpr hk
  constructor
  · rw [longitudinal_eq ht ha hk]
    positivity
  · intro u l
    rw [transverse_eq ht ha hk]
    positivity

/-- At any level other than one, transverse equality forces both fields to
vanish, including the transverse derivative of the lapse. -/
theorem transverse_zero (ht : 0 < t) (ha : t < 1) (hk : t < k)
    (hne : k ≠ 1) {u l : ℝ} (he : transverse t k u l = 0) : u = 0 ∧ l = 0 := by
  have hk' := ht.trans hk
  have h1 := sub_pos.mpr ha
  have h2 := sub_pos.mpr hk
  rw [transverse_eq ht ha hk, div_eq_zero_iff] at he
  have h := he.resolve_right (by positivity)
  have hu : u = 0 := by
    by_contra hu
    have hpos : 0 < k * t ^ 2 * u ^ 2 * (k - 1) ^ 2 :=
      mul_pos (mul_pos (mul_pos hk' (pow_pos ht _)) (sq_pos_of_ne_zero hu))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith only [h, hpos, sq_nonneg ((k + 1) * l - 2 * k * t * u)]
  have hsum : k + 1 ≠ 0 := by positivity
  exact ⟨hu, by simpa [hu, hsum] using h⟩

end Critical

end TruthMines.Results.StationaryDivergence
