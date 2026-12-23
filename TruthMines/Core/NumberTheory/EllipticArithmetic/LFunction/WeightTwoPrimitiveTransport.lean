module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# Transport of weight-two holomorphic primitives

The derivative of a positive real Möbius transform is the weight-two slash
factor. Primitive differences are constant on the upper half-plane. This
serves both the period-symbol construction and the existing Sprung period
calculation; no Fourier-growth hypothesis is needed for the transport itself.
-/

@[expose] public section

set_option autoImplicit false

open Complex UpperHalfPlane Set Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTransport

/-- A complex differentiable function with zero derivative on the upper
half-plane is constant there. -/
theorem upperHalfPlane_exists_const_of_hasDerivAt_zero (U : ℂ → ℂ)
    (hU : ∀ z : ℍ, HasDerivAt U 0 (z : ℂ)) :
    ∃ c : ℂ, ∀ z : ℍ, U z = c := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hc : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hd : DifferentiableOn ℂ U {z : ℂ | 0 < z.im} := by
    intro z hz
    exact (hU (⟨z,hz⟩ : ℍ)).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc⟩ := ho.exists_is_const_of_deriv_eq_zero hc hd (fun z hz ↦ (hU ⟨z,hz⟩).deriv)
  exact ⟨c, fun z ↦ hc z z.im_pos⟩

/-- Translating a holomorphic primitive by a positive determinant matrix
gives a primitive of the weight-two slash, up to an additive constant. -/
theorem primitive_transport_constant (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (F : ℍ → ℂ) (P Q : ℂ → ℂ) (κ : ℂ)
    (hP : ∀ z : ℍ, HasDerivAt P (κ * F z) (z : ℂ))
    (hQ : ∀ z : ℍ, HasDerivAt Q (κ * (F ∣[(2 : ℤ)] g) z) (z : ℂ)) :
    ∃ c : ℂ, ∀ z : ℍ, P (g • z : ℍ) = Q z + c := by
  let U : ℂ → ℂ := fun z ↦ P (g • ofComplex z : ℍ) - Q z
  have hd (z : ℍ) : HasDerivAt U 0 (z : ℂ) := by
    have hzc : ofComplex (z : ℂ) = z := ofComplex_apply_of_im_pos z.im_pos
    have hP' : HasDerivAt P (κ * F (g • z)) (↑(g • ofComplex (z : ℂ) : ℍ)) := by
      rw [hzc]
      exact hP (g • z)
    have hG := (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt
    have h := (hP'.comp (z : ℂ) hG).sub (hQ z)
    have he : κ * F (g • z) * ((g.val.det : ℂ) / denom g z ^ 2) -
        κ * (F ∣[(2 : ℤ)] g) z = 0 := by
      rw [ModularForm.slash_apply]
      simp only [UpperHalfPlane.σ,hg,ite_true,ContinuousAlgEquiv.refl_apply,abs_of_pos hg,
        show (2 : ℤ) - 1 = 1 by decide,zpow_one]
      rw [_root_.zpow_neg,zpow_ofNat,div_eq_mul_inv]
      simp only [Matrix.GeneralLinearGroup.val_det_apply]
      ring
    rw [he] at h
    exact h
  obtain ⟨c,hc⟩ := upperHalfPlane_exists_const_of_hasDerivAt_zero U hd
  refine ⟨c,fun z ↦ ?_⟩
  have he := hc z
  change P (g • ofComplex (z : ℂ) : ℍ) - Q z = c at he
  rw [ofComplex_apply_of_im_pos z.im_pos] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

end TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTransport
