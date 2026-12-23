module

public import TruthMines.LatticeSpectralCondition.Translation
public import TruthMines.LatticeSpectralCondition.Slices

/-!
# Fourier–Hausdorff measures and their mixed matrix coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Kernel.Positive

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder
open MeasureTheory
open scoped CStarAlgebra

variable {ι : Type*} {F : Correlation ι} (h : Positive F)

/-- The time-zero vector for a single label. -/
def field (i : ι) : h.Hilbert := h.q (Finsupp.single (i,0) 1)

theorem field_inner (i j : ι) (n : ℕ) (a : Fin 3 → ℤ) :
    inner ℂ (h.field i) (h.op (n,a) (h.field j)) = F i j n a := by
  rw [field, field, op_q, slide_single, add_zero]
  refine (FormDomain.inner_quantize h.form _ _).trans ?_
  change pairing (gram F 0) (Finsupp.single (i,0) 1) (Finsupp.single (j,(n,a)) 1) = _
  simp [pairing_single, gram]

def calculus := h.has_calculus.choose

theorem calculus_kernel (n : ℕ) (a : Fin 3 → ℤ) :
    h.calculus (kernel n a) = h.op (n,a) :=
  h.has_calculus.choose_spec n a

/-- Every label has its own positive measure in the common joint calculus. -/
def spectrumOf (i : ι) : FiniteMeasure SpectralBox :=
  ⟨vectorMeasure h.calculus (h.field i), inferInstance⟩

theorem represents (i : ι) : Represents (F i i) (h.spectrumOf i : Measure _) := by
  intro n a
  change (∫ p, kernel n a p ∂vectorMeasure h.calculus (h.field i)) = _
  rw [integral_vectorMeasure, calculus_kernel, field_inner]

/-- The support of the whole family, including accumulation points from
different observables. -/
def jointSupport : Set SpectralBox :=
  closure (⋃ i, (h.spectrumOf i : Measure SpectralBox).support)

theorem support_subset (i : ι) :
    (h.spectrumOf i : Measure SpectralBox).support ⊆ h.jointSupport :=
  (Set.subset_iUnion (fun j => (h.spectrumOf j : Measure SpectralBox).support) i).trans
    subset_closure

theorem compact_joint : IsCompact h.jointSupport := isClosed_closure.isCompact

/-- A mixed correlation is a complex functional on the same box. -/
def mixed (i j : ι) : C(SpectralBox, ℂ) →L[ℂ] ℂ where
  toFun f := inner ℂ (h.field i) (h.calculus f (h.field j))
  map_add' := by intros; rw [map_add, add_apply, inner_add_right]
  map_smul' := by intros; rw [map_smul, smul_apply, inner_smul_right]; rfl
  cont := continuous_const.inner ((map_continuous h.calculus).clm_apply continuous_const)

theorem mixed_kernel (i j : ι) (n : ℕ) (a : Fin 3 → ℤ) :
    h.mixed i j (kernel n a) = F i j n a := by
  change inner ℂ (h.field i) (h.calculus _ (h.field j)) = _
  rw [calculus_kernel, field_inner]

theorem mixed_controlled (i j : ι) : Controlled (h.mixed i j) h.jointSupport := by
  obtain ⟨C, hC⟩ := integral_controlled (h.spectrumOf j : Measure SpectralBox)
  refine ⟨‖h.field i‖ * Real.sqrt (max C 0), fun f r hr hb => ?_⟩
  have hc : ‖h.calculus f (h.field j)‖ ^ 2 ≤ max C 0 * r^2 := by
    have he : integralFunctional (h.spectrumOf j : Measure SpectralBox) (star f * f) =
        inner ℂ (h.calculus f (h.field j)) (h.calculus f (h.field j)) := by
      rw [integralFunctional_apply]
      refine (integral_vectorMeasure h.calculus (h.field j) (star f * f)).trans ?_
      rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have hi := hC (star f * f) (r^2) (sq_nonneg _) (by
      intro p hp
      rw [ContinuousMap.mul_apply, ContinuousMap.star_apply, norm_mul, norm_star, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb p (h.support_subset j hp)) 2)
    rw [he] at hi
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact ((Complex.re_le_norm _).trans hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  rw [mul_assoc]
  refine (norm_inner_le_norm (h.field i) (h.calculus f (h.field j))).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (h.field i)))
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (le_max_right _ _)]; exact hc)
    (mul_nonneg (Real.sqrt_nonneg _) hr)

end TruthMines.LatticeSpectralCondition.Kernel.Positive
