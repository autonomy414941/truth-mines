module
public import TruthMines.Results.DistributedReadoutBarrier.FrameCloseness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Opposite unitary errors cancel at first order in a projection energy. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace SymmetricEnergy

variable {α : Type} [Fintype α] [DecidableEq α] {G R : Op α} {δ : ℝ}

private def cross (x y : α → ℂ) := (overlap x y).re + (overlap y x).re

omit [DecidableEq α] in
private theorem schwarz (x y : α → ℂ) :
    cross x y ≤ vectorNormSq x + vectorNormSq y := by
  have h := vnorm_nonneg (x-y)
  simp only [← norm_self,overlap,star_sub,sub_dotProduct,dotProduct_sub,Complex.sub_re] at h
  simp only [cross,← norm_self,overlap]
  linarith

omit [DecidableEq α] in
private theorem tangent (hg : G.IsHermitian) (hp : G * G = G) (x y : α → ℂ) :
    cross (G *ᵥ x) y ≤ energy G x + energy G y := by
  have h := ((projection_effect hg hp).2 (x-y)).1
  unfold cross energy overlap at *
  rw [Matrix.star_mulVec, hg.eq,← Matrix.dotProduct_mulVec]
  simp only [star_sub,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,Complex.sub_re] at h
  linarith

private theorem moved (hr : Rᴴ * R = 1) (v w : α → ℂ) :
    overlap (R *ᵥ v - v) (R *ᵥ w - w) =
      overlap v w - overlap v (Rᴴ *ᵥ w) - (overlap v (R *ᵥ w) - overlap v w) := by
  unfold overlap
  rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hr,Matrix.one_mulVec]

private theorem rotated (hr : Rᴴ * R = 1) (hg : G.IsHermitian) (x : α → ℂ) :
    cross (R *ᵥ (G *ᵥ x) - G *ᵥ x) (R *ᵥ x - x) =
      4 * energy G x - cross (G *ᵥ x) (R *ᵥ x) - cross (G *ᵥ x) (Rᴴ *ᵥ x) := by
  unfold cross energy
  rw [moved hr,moved hr]
  have he : overlap (G *ᵥ x) x = overlap x (G *ᵥ x) := by
    unfold overlap
    rw [Matrix.star_mulVec,hg.eq,← Matrix.dotProduct_mulVec]
  have hu (A : Op α) : overlap (A *ᵥ x) (G *ᵥ x) = overlap x (Aᴴ *ᵥ G *ᵥ x) := by
    unfold overlap
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  rw [he, hu R, hu Rᴴ,Matrix.conjTranspose_conjTranspose]
  simp only [Complex.sub_re]
  ring

private theorem lower (hr : Rᴴ * R = 1) (hg : G.IsHermitian) (hp : G*G=G)
    (hd : ∀ v, vectorNormSq (R *ᵥ v - v) ≤ δ^2 * vectorNormSq v) (x : α → ℂ) :
    2 * energy G x ≤ energy G (R *ᵥ x) + energy G (Rᴴ *ᵥ x) +
      2 * (δ^2 * vectorNormSq x) := by
  have h := schwarz (R *ᵥ (G *ᵥ x) - G *ᵥ x) (R *ᵥ x - x)
  rw [rotated hr hg] at h
  have he := mul_le_mul_of_nonneg_left ((projection_effect hg hp).2 x).2 (sq_nonneg δ)
  rw [(energy_proj hg hp x).1] at he
  linarith [hd (G *ᵥ x),hd x,tangent hg hp x (R *ᵥ x),tangent hg hp x (Rᴴ *ᵥ x)]

public theorem control (hr : Rᴴ * R = 1) (hg : G.IsHermitian) (hp : G*G=G)
    (hd : ∀ v, vectorNormSq (R *ᵥ v - v) ≤ δ^2 * vectorNormSq v) (x : α → ℂ) :
    |energy G (R *ᵥ x) + energy G (Rᴴ *ᵥ x) - 2 * energy G x| ≤
      2 * (δ^2 * vectorNormSq x) := by
  have h0 : (1-G).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,hg.eq]
  have hp' : (1-G)*(1-G)=1-G := by
    rw [mul_sub,mul_one,sub_mul,one_mul,hp,sub_self,sub_zero]
  have he (y : α → ℂ) : energy (1-G) y = vectorNormSq y - energy G y := by
    unfold energy overlap
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub, Complex.sub_re]
    exact congrArg (· - _) (norm_self _)
  have h1 : vectorNormSq (R *ᵥ x) = vectorNormSq x := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      FormNorm.pulled (U := Rᴴ) (by rw [Matrix.conjTranspose_conjTranspose,hr]) x
  have h := lower hr h0 hp' hd x
  rw [he,he,he,h1, FormNorm.pulled (mul_eq_one_comm.mp hr)] at h
  exact abs_le.mpr ⟨by linarith [lower hr hg hp hd x],by linarith⟩

end SymmetricEnergy

end
end TruthMines.Results.DistributedReadoutBarrier
