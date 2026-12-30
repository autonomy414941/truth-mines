module
public import TruthMines.Results.DistributedReadoutBarrier.MeterReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Equal norms and uniform conditioning on the matching part of the two raw subspaces. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Meter α β} {f g : β → ℂ}


namespace Meter

variable {z : Fin M.symbols → ℂ}

omit [DecidableEq α]

private theorem crossed (h : M.valid) (hz : (∑ y, star (z y) * z y) = 1)
    {b c : Bool} (he : b ≠ c) (x y : β → ℂ) :
    overlap (M.raw z b *ᵥ x) (M.raw z c *ᵥ y) = 0 := by
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, raw_gram h hz,
    ite_eq_right he, Matrix.zero_mulVec, dotProduct_zero]

public theorem same_clean (h : M.valid) (hf : M.ports.fits f) (z : Fin M.symbols → ℂ)
    (x : β → ℂ) :
    M.P *ᵥ M.raw z true *ᵥ Matrix.diagonal f *ᵥ x = M.P *ᵥ M.raw z false *ᵥ x := by
  rw [Matrix.mulVec_mulVec (M := M.raw _ _) (N := Matrix.diagonal f),
    Matrix.mulVec_mulVec, contracted h hf, ← Matrix.mulVec_mulVec]

private theorem clean_half (h : M.valid) (hf : M.ports.fits f)
    (hz : (∑ y, star (z y) * z y) = 1) (x : β → ℂ) :
    2 * energy M.P (M.raw z false *ᵥ x) ≤ vectorNormSq x := by
  let u := M.raw z false *ᵥ x
  let w := M.raw z true *ᵥ (Matrix.diagonal f *ᵥ x)
  have h0 : overlap u w = 0 := crossed h hz (by decide) _ _
  have h1 : overlap w u = 0 := crossed h hz (by decide) _ _
  have he : vectorNormSq (u+w) = vectorNormSq x + vectorNormSq x := by
    rw [← norm_self]
    unfold overlap at *
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, h0, h1, add_zero, zero_add,
      Complex.add_re]
    exact congrArg₂ (· + ·) ((norm_self _).trans (raw_isometry h hz _ _))
      ((norm_self _).trans ((raw_isometry h hz _ _).trans (phase_isometry hf _)))
  have hp : M.P *ᵥ (u+w) = (2:ℂ) • (M.P *ᵥ u) := by
    rw [Matrix.mulVec_add, show M.P *ᵥ w = M.P *ᵥ u from same_clean h hf z x,
      two_smul ℂ]
  have hb := (projection_effect h.project h.idem).2 (u+w) |>.2
  rw [(energy_proj h.project h.idem _).1, hp, norm_scalar, he] at hb
  rw [(energy_proj h.project h.idem _).1]
  norm_num at hb
  change 2 * vectorNormSq (M.P *ᵥ u) ≤ _
  linarith

private theorem dress_energy (h : M.valid) (ρ : ℂ) (z : Fin M.symbols → ℂ) (b : Bool)
    (x : β → ℂ) :
    vectorNormSq (M.dress ρ z b *ᵥ x) =
      ‖ρ‖^2 * (vectorNormSq (M.raw z b *ᵥ x) - energy M.P (M.raw z b *ᵥ x)) +
        vectorNormSq (M.P *ᵥ (M.raw z b *ᵥ x)) := by
  let u := M.raw z b *ᵥ x
  let v := M.dress ρ z b *ᵥ x
  have ev : v = ρ • u + (1-ρ) • (M.P *ᵥ u) := by
    simp only [v, u, dress, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  have hp : M.P *ᵥ v = M.P *ᵥ u := by
    rw [ev, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec (M := M.P) (N := M.P), h.idem, ← add_smul, add_sub_cancel, one_smul]
  have eq : v - M.P *ᵥ v = ρ • (u - M.P *ᵥ u) := by
    rw [hp, ev, sub_smul, one_smul, smul_sub]
    abel
  have hv := (energy_proj h.project h.idem v).2
  rw [eq, norm_scalar, (energy_proj h.project h.idem u).2, (energy_proj h.project h.idem v).1,
    hp] at hv
  exact (eq_sub_iff_add_eq.mp hv).symm

public theorem filter_lower (h : M.valid) (hf : M.ports.fits f) (ρ : ℂ)
    (hz : (∑ y, star (z y) * z y) = 1) (x : β → ℂ) :
    ‖ρ‖^2 * vectorNormSq x ≤ 2 * vectorNormSq (M.dress ρ z false *ᵥ x) := by
  rw [dress_energy h, raw_isometry h hz]
  linarith [mul_le_mul_of_nonneg_left (clean_half h hf hz x) (sq_nonneg ‖ρ‖),
    vnorm_nonneg (M.P *ᵥ (M.raw z false *ᵥ x))]

public theorem match_size (h : M.valid) (hf : M.ports.fits f) (ρ : ℂ)
    (hz : (∑ y, star (z y) * z y) = 1) (x : β → ℂ) :
    vectorNormSq (M.dress ρ z true *ᵥ Matrix.diagonal f *ᵥ x) =
      vectorNormSq (M.dress ρ z false *ᵥ x) := by
  rw [dress_energy h, dress_energy h, raw_isometry h hz, raw_isometry h hz,
    (energy_proj h.project h.idem _).1, (energy_proj h.project h.idem _).1,
    phase_isometry hf, same_clean h hf]

end Meter

end
end TruthMines.Results.DistributedReadoutBarrier
