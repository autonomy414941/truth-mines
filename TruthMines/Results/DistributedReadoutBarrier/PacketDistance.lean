module
public import TruthMines.Results.DistributedReadoutBarrier.PacketTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Distance of physical kernel vectors without a bound on filter condition numbers. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {R : ChangeRow α β} {i : Option Bool} {δ : ℝ}


namespace ChangeRow

variable {ρ s t : ℂ}

private theorem tilt_zero (h : R.valid) (ht : star s * s + star t * t = 1)
    {b c : Bool} (hbc : b ≠ c) (x y : β → ℂ) :
    overlap (R.tilted s t b *ᵥ x) (R.tilted s t c *ᵥ y) = 0 := by
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    tilt_gram h ht, ite_eq_right hbc, Matrix.zero_mulVec, dotProduct_zero]

public theorem same_clean (h : R.valid) (s t : ℂ) (i : Option Bool) (x : β → ℂ) :
    R.P *ᵥ (R.tilted s t true *ᵥ (R.route i *ᵥ x)) =
    R.P *ᵥ (R.tilted s t false *ᵥ x) := by
  rw [Matrix.mulVec_mulVec (M := R.tilted s t true) (N := R.route i), Matrix.mulVec_mulVec,
    tilt_contracted h, ← Matrix.mulVec_mulVec]

private theorem clean_half (h : R.valid) (ht : star s * s + star t * t = 1)
    (x : β → ℂ) :
    2 * energy R.P (R.tilted s t false *ᵥ x) ≤ vectorNormSq x := by
  let u := R.tilted s t false *ᵥ x
  let w := R.tilted s t true *ᵥ (R.route none *ᵥ x)
  have h0 : overlap u w = 0 := tilt_zero h ht (by decide) _ _
  have h1 : overlap w u = 0 := tilt_zero h ht (by decide) _ _
  have he : vectorNormSq (u+w) = vectorNormSq x + vectorNormSq x := by
    rw [← norm_self]
    unfold overlap at *
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, h0, h1, add_zero, zero_add,
      Complex.add_re]
    exact congrArg₂ (· + ·) ((norm_self _).trans (tilted_norm h ht _ _))
      ((norm_self _).trans ((tilted_norm h ht _ _).trans (route_norm h _ _)))
  have hp : R.P *ᵥ (u+w) = (2:ℂ) • (R.P *ᵥ u) := by
    rw [Matrix.mulVec_add, show R.P *ᵥ w = R.P *ᵥ u from same_clean h s t none x,
      two_smul ℂ]
  have hb := (projection_effect h.project h.idem).2 (u+w) |>.2
  rw [(energy_proj h.project h.idem _).1, hp, norm_scalar, he] at hb
  rw [(energy_proj h.project h.idem _).1]
  norm_num at hb
  change 2 * vectorNormSq (R.P *ᵥ u) ≤ _
  linarith

private theorem filtered_size (h : R.valid) (ρ s t : ℂ) (b : Bool) (x : β → ℂ) :
    vectorNormSq (R.dressed ρ s t b *ᵥ x) =
      ‖ρ‖^2 * (vectorNormSq (R.tilted s t b *ᵥ x) - energy R.P (R.tilted s t b *ᵥ x)) +
        vectorNormSq (R.P *ᵥ (R.tilted s t b *ᵥ x)) := by
  let u := R.tilted s t b *ᵥ x
  let v := R.dressed ρ s t b *ᵥ x
  have ev : v = ρ • u + (1-ρ) • (R.P *ᵥ u) := by
    simp only [v, u, dressed, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  have hp : R.P *ᵥ v = R.P *ᵥ u := by
    rw [ev, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec (M := R.P) (N := R.P),
      h.idem, ← add_smul, add_sub_cancel, one_smul]
  have eq : v - R.P *ᵥ v = ρ • (u - R.P *ᵥ u) := by
    rw [hp, ev, sub_smul, one_smul, smul_sub]
    abel
  have hv := (energy_proj h.project h.idem v).2
  rw [eq, norm_scalar, (energy_proj h.project h.idem u).2, (energy_proj h.project h.idem v).1,
    hp] at hv
  exact (eq_sub_iff_add_eq.mp hv).symm

public theorem filter_lower (h : R.valid) (ρ : ℂ) (ht : star s * s + star t * t = 1)
    (x : β → ℂ) :
    ‖ρ‖^2 * vectorNormSq x ≤ 2 * vectorNormSq (R.dressed ρ s t false *ᵥ x) := by
  rw [filtered_size h, tilted_norm h ht]
  linarith [mul_le_mul_of_nonneg_left (clean_half h ht x) (sq_nonneg ‖ρ‖),
    vnorm_nonneg (R.P *ᵥ (R.tilted s t false *ᵥ x))]

public theorem same_size (h : R.valid) (ρ : ℂ) (ht : star s * s + star t * t = 1)
    (i : Option Bool) (x : β → ℂ) :
    vectorNormSq (R.dressed ρ s t true *ᵥ (R.route i *ᵥ x)) =
      vectorNormSq (R.dressed ρ s t false *ᵥ x) := by
  rw [filtered_size h, filtered_size h, tilted_norm h ht, tilted_norm h ht,
    (energy_proj h.project h.idem _).1, (energy_proj h.project h.idem _).1,
    route_norm h, same_clean h]

end ChangeRow

end
end TruthMines.Results.DistributedReadoutBarrier
