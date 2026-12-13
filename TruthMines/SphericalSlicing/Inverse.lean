module

public import TruthMines.SphericalSlicing.Discrepancy

/-!
# Inverse stability for spherical sliced transport

On the n-dimensional unit sphere the n-th power of the full dual
one-Wasserstein distance is bounded by the mean dual one-Wasserstein
distance of the normalized two-dimensional projections.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scaleCost (n : ℕ) := 1 + loss n * (moment + meanRadius n) / moment

def stabilityCost (n : ℕ) := (2 * scaleCost n)^n * (inverseMoment n * arcCost)

lemma scaleCost_one (n : ℕ) : 1 ≤ scaleCost n := by
  have := moment_pos
  have := loss_pos n
  have := meanRadius_pos n
  exact le_add_of_nonneg_right (by positivity)

lemma stabilityCost_pos (n : ℕ) : 0 < stabilityCost n := by
  have := zero_lt_one.trans_le (scaleCost_one n)
  have := inverseMoment_pos n
  have := arcCost_pos
  unfold stabilityCost
  positivity

private lemma optimize {n : ℕ} (hn : 0 < n) {A W D : ℝ} (ha : 1 ≤ A)
    (hw : 0 ≤ W) (hb : W ≤ 2) (hd : 0 ≤ D)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε^n * W ≤ A * ε * (ε^n + D)) :
    W^n ≤ (2*A)^n * D := by
  have hp : 0 < A := by linarith
  rcases hw.eq_or_lt with he|he
  · rw [← he, zero_pow hn.ne']
    positivity
  let ε := W / (2*A)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := (div_le_one (by positivity : 0 < 2*A)).mpr (by linarith)
  have key := h ε hε hε'
  have eq : W = 2*A*ε := (mul_div_cancel₀ _ (by positivity : 2*A ≠ 0)).symm
  have H : ε^n ≤ D := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hε)
    rw [eq] at key
    linarith only [key]
  rw [eq, mul_pow]
  exact mul_le_mul_of_nonneg_left H (by positivity)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

local notation "S" => sphere (0 : E) 1
variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Inverse Hölder estimate, uniform over all pairs of probability laws.
The exponent uses the intrinsic dimension of the sphere. -/
theorem inverse {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 2 ≤ n) :
    chord μ ν ^ n ≤ stabilityCost n * sliced μ ν := by
  have hm := moment_pos
  have hs := sliced_nonneg μ ν
  have hi := inverseMoment_pos n
  have hc := arcCost_pos
  have hl := loss_pos n
  rw [stabilityCost, mul_assoc]
  apply optimize (by omega) (scaleCost_one n) (chord_nonneg μ ν) (chord_bound μ ν) (by positivity)
  intro ε he hε
  apply le_of_mul_le_mul_left _ hm
  rw [show moment * (ε^n * chord μ ν) = ε^n * moment * chord μ ν by ring]
  refine (reconstruction μ ν hd hn he hε).trans ?_
  have h : (moment + meanRadius n) * ε^n + moment * hemispheres μ ν (fun _ => 1) +
      wedges μ ν ≤ (moment + meanRadius n) *
        (ε^n + inverseMoment n * arcCost * sliced μ ν) := by
    linarith only [mul_le_mul_of_nonneg_left (hemispheres_le μ ν hd hn) hm.le,
      wedges_le μ ν hd hn]
  refine (mul_le_mul_of_nonneg_left h (mul_pos hl he).le).trans ?_
  have ht : moment * scaleCost n = moment + loss n * (moment + meanRadius n) := by
    rw [scaleCost, mul_add, mul_one, mul_div_cancel₀ _ hm.ne']
  rw [← mul_assoc moment, ← mul_assoc moment, ht]
  linarith only [show 0 ≤ moment * ε * (ε^n + inverseMoment n * arcCost * sliced μ ν)
    by positivity]

end TruthMines.SphericalSlicing
