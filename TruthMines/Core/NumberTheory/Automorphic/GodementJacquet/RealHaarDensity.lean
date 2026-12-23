/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealMatrixFourier
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealSphericalIntegral

/-! # Exact real matrix-density normalization

A determinant moment in the trivial unramified representation computes the
scalar between compact-normalized Haar and the self-dual matrix density.
The moment on the additive side is a normalized Gaussian integral; its
singular-matrix complement has measure zero.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open scoped ENNReal Matrix.Norms.Operator

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

private theorem weighted_haar_gaussian_moment (n : ℕ) :
    (∫ g : Gn n ℝ, (|g.val.det| ^ n : ℝ) • matrixGaussian g.val ∂realGLWeighted n) = 1 := by
  have h (A : Matrix (Fin n) (Fin n) ℝ) :
      A ∈ Set.range (fun g : Gn n ℝ => g.val) ↔ A.det ≠ 0 := by
    constructor
    · rintro ⟨g, rfl⟩
      exact g.det_ne_zero
    · intro hA
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hA, rfl⟩
  have hae : ∀ᵐ A ∂realMatrixMeasure n, A.det ≠ 0 := ae_iff.mpr (by
    simpa only [not_ne_iff] using realMatrixMeasure_singular n)
  have hm := Measure.restrict_eq_self_of_ae_mem (hae.mono fun A hA => (h A).2 hA)
  have hi := realGLWeighted_integral_matrix (n := n) matrixGaussian
  rw [hm, matrixGaussian_integral] at hi
  exact hi

private theorem normalized_haar_gaussian_moment (n : ℕ) :
    (∫ g : Gn n ℝ, (|g.val.det| ^ n : ℝ) • matrixGaussian g.val ∂realGLHaar n) =
      ∏ j : Fin n, Complex.Gammaℝ ((j.val : ℂ) + 1) := by
  let a (j : Fin n) : ℂ := -rootShift j
  let s : ℂ := ((n : ℂ) + 1) / 2
  have hs (j : Fin n) : s + a j = (j.val : ℂ) + 1 := by
    dsimp [a, s, rootShift]
    ring
  have ha (g : Gn n ℝ) : sphericalVector a g = 1 := by
    simp [sphericalVector, a]
  have hc (g : Gn n ℝ) : realSphericalCoefficient a g = 1 := by
    let : IsProbabilityMeasure (realCompactHaar n) := realCompactHaar_isProbability n
    simp [realSphericalCoefficient, ha]
  have hp : s + ((n : ℂ) - 1) / 2 = (n : ℂ) := by
    dsimp [s]
    ring
  have hf (g : Gn n ℝ) : realSphericalZetaIntegrand a s g =
      (|g.val.det| ^ n : ℝ) • matrixGaussian g.val := by
    rw [realSphericalZetaIntegrand, hc, one_mul, localGaussianWeight, hp,
      Complex.cpow_natCast, ← Complex.ofReal_pow, Complex.real_smul, mul_comm]
  have hz := (realSphericalZeta_group_integral a s (fun j => by
    rw [hs, Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity)).2
  simpa only [hf, hs] using hz

/-- Relative to self-dual entry Lebesgue and the determinant density,
the compact-normalized real Haar measure has scalar
Γℝ(1) ⋯ Γℝ(n). -/
theorem realGLHaar_eq_entry_determinant_density (n : ℕ) :
    realGLHaar n =
      ENNReal.ofReal ((∏ j : Fin n, Complex.Gammaℝ ((j.val : ℂ) + 1)).re) •
        realGLWeighted n := by
  obtain ⟨c, hcFin, hc⟩ := exists_realGLHaar_eq_smul_matrixDensity n
  have hZ := normalized_haar_gaussian_moment n
  rw [hc, integral_smul_measure, weighted_haar_gaussian_moment] at hZ
  have hReal : c.toReal = (∏ j : Fin n, Complex.Gammaℝ ((j.val : ℂ) + 1)).re := by
    simpa only [Complex.real_smul, mul_one, Complex.ofReal_re] using congrArg Complex.re hZ
  rw [← hReal, ENNReal.ofReal_toReal hcFin]
  exact hc

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
