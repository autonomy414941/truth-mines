import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import TruthMines.WaveComparison.RotationFrame

/-!
# The averaged Laplacian identity on spheres

For a `C²` function `H` on three-dimensional Euclidean space, Haar measure `dg` on `O(3)` and
`e = frame g 0`,
`∫ (2 ∂_e H + r ∂_e² H)(x₀ + r e) dg = r ∫ (ΔH)(x₀ + r e) dg`.
It replaces the divergence theorem on balls in the proof of Kirchhoff's formula. The proof
differentiates averages, which are invariant under rotations of the frame, at angle zero.
-/

open MeasureTheory Set TruthMines.Core.OrthogonalHaar
open scoped Laplacian

namespace TruthMines.WaveComparison

section Tangential

variable {D : E3 → E3 →L[ℝ] ℝ} {D₂ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}

/-- The tangential component of a covector field `D` on a sphere, as a function of the angle and of
the frame. -/
noncomputable def tang (D : E3 → E3 →L[ℝ] ℝ) (x₀ : E3) (r : ℝ) (j : Fin 3) (a : ℝ) (g : Orth 3) :
    ℝ :=
  D (x₀ + r • rotP (frame g 0) (frame g j) a) (rotQ (frame g 0) (frame g j) a)

/-- The derivative of `tang` with respect to the angle. -/
noncomputable def tangDeriv (D : E3 → E3 →L[ℝ] ℝ) (D₂ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x₀ : E3)
    (r : ℝ) (j : Fin 3) (a : ℝ) (g : Orth 3) : ℝ :=
  D₂ (x₀ + r • rotP (frame g 0) (frame g j) a) (r • rotQ (frame g 0) (frame g j) a)
      (rotQ (frame g 0) (frame g j) a)
    + D (x₀ + r • rotP (frame g 0) (frame g j) a) (-rotP (frame g 0) (frame g j) a)

theorem hasDerivAt_tang (hD : ∀ y, HasFDerivAt D (D₂ y) y) (x₀ : E3) (r : ℝ) (j : Fin 3) (a : ℝ)
    (g : Orth 3) :
    HasDerivAt (fun b => tang D x₀ r j b g) (tangDeriv D D₂ x₀ r j a g) a := by
  have hx : HasDerivAt (fun b => x₀ + r • rotP (frame g 0) (frame g j) b)
      (r • rotQ (frame g 0) (frame g j) a) a :=
    ((hasDerivAt_rotP _ _ a).const_smul r).const_add x₀
  exact ((hD _).comp_hasDerivAt a hx).clm_apply (hasDerivAt_rotQ _ _ a)

/-- The average over `O(3)` of the tangential component of `D` along the rotated frame does not
depend on the angle. -/
theorem integral_tang (D : E3 → E3 →L[ℝ] ℝ) (x₀ : E3) (r : ℝ) {j : Fin 3} (hj : j ≠ 0) (a : ℝ) :
    ∫ g, tang D x₀ r j a g ∂(orthHaar 3)
      = ∫ g, D (x₀ + r • frame g 0) (frame g j) ∂(orthHaar 3) := by
  obtain ⟨k, hk⟩ := exists_rotation hj
  rw [← integral_mul_left_eq_self (μ := orthHaar 3)
    (fun g => D (x₀ + r • frame g 0) (frame g j)) (k a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  obtain ⟨h1, h2⟩ := hk a g
  simp only [tang, h1, h2]

theorem continuous_point (x₀ : E3) (r : ℝ) (j : Fin 3) :
    Continuous (fun z : ℝ × Orth 3 => x₀ + r • rotP (frame z.2 0) (frame z.2 j) z.1) :=
  continuous_const.add ((continuous_rotP j).const_smul r)

theorem continuous_tang (hDc : Continuous D) (x₀ : E3) (r : ℝ) (j : Fin 3) :
    Continuous (fun z : ℝ × Orth 3 => tang D x₀ r j z.1 z.2) :=
  (hDc.comp (continuous_point x₀ r j)).clm_apply (continuous_rotQ j)

theorem continuous_tangDeriv (hDc : Continuous D) (hD₂c : Continuous D₂) (x₀ : E3) (r : ℝ)
    (j : Fin 3) : Continuous (fun z : ℝ × Orth 3 => tangDeriv D D₂ x₀ r j z.1 z.2) :=
  (((hD₂c.comp (continuous_point x₀ r j)).clm_apply ((continuous_rotQ j).const_smul r)).clm_apply
    (continuous_rotQ j)).add
      ((hDc.comp (continuous_point x₀ r j)).clm_apply (continuous_rotP j).neg)

theorem tangDeriv_zero (D : E3 → E3 →L[ℝ] ℝ) (D₂ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x₀ : E3) (r : ℝ)
    (j : Fin 3) (g : Orth 3) :
    tangDeriv D D₂ x₀ r j 0 g = r * D₂ (x₀ + r • frame g 0) (frame g j) (frame g j)
      - D (x₀ + r • frame g 0) (frame g 0) := by
  simp only [tangDeriv, rotP_zero, rotQ_zero, map_smul, smul_apply,
    smul_eq_mul, map_neg]
  ring

theorem hasDerivAt_integral_tang (hD : ∀ y, HasFDerivAt D (D₂ y) y) (hDc : Continuous D)
    (hD₂c : Continuous D₂) (x₀ : E3) (r : ℝ) (j : Fin 3) :
    HasDerivAt (fun a => ∫ g, tang D x₀ r j a g ∂(orthHaar 3))
      (∫ g, tangDeriv D D₂ x₀ r j 0 g ∂(orthHaar 3)) 0 :=
  hasDerivAt_integral_of_compact (μ := orthHaar 3) isOpen_univ (mem_univ (0 : ℝ))
    (fun a _ g => hasDerivAt_tang hD x₀ r j a g)
    (fun a _ => Continuous.uncurry_left (f := tang D x₀ r j) a (continuous_tang hDc x₀ r j))
    (continuous_tangDeriv hDc hD₂c x₀ r j).continuousOn

/-- Differentiating `integral_tang` at angle zero. -/
theorem integral_tangential (hD : ∀ y, HasFDerivAt D (D₂ y) y) (hDc : Continuous D)
    (hD₂c : Continuous D₂) (x₀ : E3) (r : ℝ) {j : Fin 3} (hj : j ≠ 0) :
    ∫ g, (r * D₂ (x₀ + r • frame g 0) (frame g j) (frame g j)
      - D (x₀ + r • frame g 0) (frame g 0)) ∂(orthHaar 3) = 0 := by
  have hder := hasDerivAt_integral_tang hD hDc hD₂c x₀ r j
  rw [funext (integral_tang D x₀ r hj)] at hder
  rw [← hder.unique (hasDerivAt_const _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g =>
    (tangDeriv_zero D D₂ x₀ r j g).symm)

end Tangential

/-- Bookkeeping for the averaged Laplacian identity. -/
theorem integral_combine {A₀ A₁ A₂ B : Orth 3 → ℝ} (r : ℝ) (h₀ : Continuous A₀)
    (h₁ : Continuous A₁) (h₂ : Continuous A₂) (hB : Continuous B)
    (e₁ : ∫ g, (r * A₁ g - B g) ∂(orthHaar 3) = 0) (e₂ : ∫ g, (r * A₂ g - B g) ∂(orthHaar 3) = 0) :
    ∫ g, (2 * B g + r * A₀ g) ∂(orthHaar 3) = ∫ g, r * (A₀ g + A₁ g + A₂ g) ∂(orthHaar 3) := by
  have i₀ : Integrable (fun g => 2 * B g + r * A₀ g) (orthHaar 3) :=
    integrable_of_continuous ((hB.const_mul 2).add (h₀.const_mul r))
  have i₁ : Integrable (fun g => r * A₁ g - B g) (orthHaar 3) :=
    integrable_of_continuous ((h₁.const_mul r).sub hB)
  have i₂ : Integrable (fun g => r * A₂ g - B g) (orthHaar 3) :=
    integrable_of_continuous ((h₂.const_mul r).sub hB)
  have i₁₂ : Integrable (fun g => (r * A₁ g - B g) + (r * A₂ g - B g)) (orthHaar 3) := i₁.add i₂
  have hsplit : (fun g => r * (A₀ g + A₁ g + A₂ g)) = fun g =>
      (2 * B g + r * A₀ g) + ((r * A₁ g - B g) + (r * A₂ g - B g)) := by
    funext g; ring
  rw [hsplit, integral_add i₀ i₁₂, integral_add i₁ i₂, e₁, e₂, add_zero, add_zero]

/-- The Laplacian in the rotated frame. -/
theorem laplacian_eq_frame (H : E3 → ℝ) (y : E3) (g : Orth 3) :
    Δ H y = fderiv ℝ (fderiv ℝ H) y (frame g 0) (frame g 0)
      + fderiv ℝ (fderiv ℝ H) y (frame g 1) (frame g 1)
      + fderiv ℝ (fderiv ℝ H) y (frame g 2) (frame g 2) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis H (frameBasis g)]
  simp [Fin.sum_univ_three, frameBasis_apply, iteratedFDeriv_two_apply]

/-- **Averaged Laplacian identity on spheres in three dimensions.** -/
theorem integral_radial_eq_integral_laplacian {H : E3 → ℝ} (hH : ContDiff ℝ 2 H) (x₀ : E3)
    (r : ℝ) :
    ∫ g, (2 * fderiv ℝ H (x₀ + r • frame g 0) (frame g 0)
      + r * fderiv ℝ (fderiv ℝ H) (x₀ + r • frame g 0) (frame g 0) (frame g 0)) ∂(orthHaar 3)
    = ∫ g, r * Δ H (x₀ + r • frame g 0) ∂(orthHaar 3) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have hDd : ∀ y, HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) y) y :=
    fun y => ((hD.differentiable (by norm_num)) y).hasFDerivAt
  have hDc : Continuous (fderiv ℝ H) := hD.continuous
  have hD₂c : Continuous (fderiv ℝ (fderiv ℝ H)) := hD.continuous_fderiv (by norm_num)
  have hxc : Continuous (fun g : Orth 3 => x₀ + r • frame g 0) :=
    continuous_const.add ((continuous_frame 0).const_smul r)
  have c1 : Continuous (fun g : Orth 3 => fderiv ℝ H (x₀ + r • frame g 0) (frame g 0)) :=
    (hDc.comp hxc).clm_apply (continuous_frame 0)
  have c2 : ∀ j, Continuous (fun g : Orth 3 =>
      fderiv ℝ (fderiv ℝ H) (x₀ + r • frame g 0) (frame g j) (frame g j)) :=
    fun j => ((hD₂c.comp hxc).clm_apply (continuous_frame j)).clm_apply (continuous_frame j)
  rw [integral_combine r (c2 0) (c2 1) (c2 2) c1
    (integral_tangential hDd hDc hD₂c x₀ r (by decide))
    (integral_tangential hDd hDc hD₂c x₀ r (by decide))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [laplacian_eq_frame H _ g]

end TruthMines.WaveComparison
