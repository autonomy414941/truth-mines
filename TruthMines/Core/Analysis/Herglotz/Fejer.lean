module

public import TruthMines.Core.Analysis.Herglotz.Moments
import all TruthMines.Core.Analysis.Herglotz.Moments
import all TruthMines.Core.Analysis.Herglotz.BoxCount
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positive Fejér densities for lattice positive-type functions

A finite Gram matrix of the lattice function gives a nonnegative
trigonometric polynomial, with Fourier coefficients equal to the
actual positive-type values times the box overlap fractions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ComplexOrder BigOperators Topology ENNReal
noncomputable section

namespace TruthMines.Core.Analysis.Herglotz

open UnitAddTorus
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {d : Type*} [Fintype d] [DecidableEq d]

private def boxFejer (φ : (d → ℤ) → ℂ) (n : ℕ) (z : UnitAddTorus d) : ℂ :=
  (Fintype.card (Box d (n+1)) : ℂ)⁻¹ *
    ∑ x : Box d (n+1), ∑ y : Box d (n+1),
      φ (boxPoint y-boxPoint x) * mFourier (-(boxPoint y-boxPoint x)) z

private theorem continuous_boxFejer (φ : (d → ℤ) → ℂ) (n : ℕ) :
    Continuous (boxFejer φ n) := by
  unfold boxFejer
  fun_prop

private theorem finite_box_posSemidef {φ : (d → ℤ) → ℂ} (hφ : IsLatticePositiveType φ) (n : ℕ) :
    Matrix.PosSemidef (fun x y : Box d (n+1) ↦ φ (boxPoint y-boxPoint x)) := by
  classical
  let e := Fintype.equivFin (Box d (n+1))
  have h := hφ _ (fun i ↦ Multiplicative.ofAdd (boxPoint (e.symm i)))
  have hp := h.submatrix e
  have he : (fun x y : Box d (n+1) ↦ φ (boxPoint y-boxPoint x)) =
      (fun x y : Box d (n+1) ↦ φ (-boxPoint x+boxPoint y)) := by
    funext x y
    congr 1
    abel
  rw [he]
  change Matrix.PosSemidef (fun x y : Box d (n+1) ↦ φ (-boxPoint (e.symm (e x))+boxPoint (e.symm (e y)))) at hp
  simpa only [e.symm_apply_apply] using hp

private theorem boxFejer_nonneg {φ : (d → ℤ) → ℂ} (hφ : IsLatticePositiveType φ) (n : ℕ)
    (z : UnitAddTorus d) : 0 ≤ boxFejer φ n z := by
  classical
  let c := fun x : Box d (n+1) ↦ mFourier (-(boxPoint x)) z
  have h := (finite_box_posSemidef hφ n).dotProduct_mulVec_nonneg c
  have he : (∑ x : Box d (n+1), ∑ y : Box d (n+1),
      φ (boxPoint y-boxPoint x) * mFourier (-(boxPoint y-boxPoint x)) z) =
      dotProduct (star c) (Matrix.mulVec (fun x y : Box d (n+1) ↦ φ (boxPoint y-boxPoint x)) c) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have hxy : -(boxPoint y-boxPoint x) = boxPoint x + -(boxPoint y) := by abel
    simp only [c,hxy,mFourier_add,mFourier_neg,starRingEnd_apply,star_star]
    ring
  unfold boxFejer
  rw [he]
  have hcast : (0:ℂ) ≤ (Fintype.card (Box d (n+1)) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  exact mul_nonneg hcast h

private theorem boxFejer_re_nonneg {φ : (d → ℤ) → ℂ} (hφ : IsLatticePositiveType φ) (n : ℕ)
    (z : UnitAddTorus d) : 0 ≤ (boxFejer φ n z).re :=
  (Complex.nonneg_iff.mp (boxFejer_nonneg hφ n z)).1

private theorem boxFejer_ofReal_re {φ : (d → ℤ) → ℂ} (hφ : IsLatticePositiveType φ) (n : ℕ)
    (z : UnitAddTorus d) : ((boxFejer φ n z).re : ℂ) = boxFejer φ n z := by
  apply Complex.ext
  · simp
  · exact (Complex.nonneg_iff.mp (boxFejer_nonneg hφ n z)).2

private theorem integral_boxFejer_mFourier (φ : (d → ℤ) → ℂ) (n : ℕ) (k : d → ℤ) :
    (∫ z, boxFejer φ n z * mFourier k z ∂(torusHaar d)) =
      ((boxOverlap (n+1) k : ℝ) : ℂ)*φ k := by
  classical
  let N := n+1
  have he (z : UnitAddTorus d) : boxFejer φ n z*mFourier k z =
      (Fintype.card (Box d N) : ℂ)⁻¹ * ∑ x : Box d N, ∑ y : Box d N,
        φ (boxPoint y-boxPoint x) * mFourier (k-(boxPoint y-boxPoint x)) z := by
    unfold boxFejer
    rw [mul_assoc]
    congr 1
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_assoc, ← mFourier_add]
    congr 2
    abel_nf
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum]
  · have hf (x : Box d N) :
        (∫ z, ∑ y : Box d N, φ (boxPoint y-boxPoint x)*
          mFourier (k-(boxPoint y-boxPoint x)) z ∂(torusHaar d)) =
        ∑ y : Box d N, φ (boxPoint y-boxPoint x) *
          (if k-(boxPoint y-boxPoint x)=0 then 1 else 0) := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul,integral_mFourier]
      · intro y _
        exact continuous_integrable_torus (by fun_prop)
    simp_rw [hf]
    have hg (x y : Box d N) : φ (boxPoint y-boxPoint x) *
        (if k-(boxPoint y-boxPoint x)=0 then 1 else 0) =
        if boxPoint y-boxPoint x=k then φ k else 0 := by
      by_cases h : boxPoint y-boxPoint x=k
      · simp [h]
      · have hh : k-(boxPoint y-boxPoint x) ≠ 0 := by
          exact fun hz ↦ h (sub_eq_zero.mp hz).symm
        simp [h,hh]
    simp_rw [hg]
    rw [boxPair_sum]
    unfold boxOverlap
    push_cast
    dsimp only [N]
    ring
  · intro x _
    exact continuous_integrable_torus (by fun_prop)

private def fejerDensity (φ : (d → ℤ) → ℂ) (n : ℕ) (z : UnitAddTorus d) : ℝ≥0∞ :=
  ENNReal.ofReal (boxFejer φ n z).re

private theorem measurable_fejerDensity (φ : (d → ℤ) → ℂ) (n : ℕ) :
    Measurable (fejerDensity φ n) :=
  (Complex.continuous_re.comp (continuous_boxFejer φ n)).measurable.ennreal_ofReal

private def fejerMeasure (φ : (d → ℤ) → ℂ) (n : ℕ) : FiniteMeasure (UnitAddTorus d) :=
  ⟨(torusHaar d).withDensity (fejerDensity φ n), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hi : Integrable (fun z ↦ (boxFejer φ n z).re) (torusHaar d) :=
      continuous_integrable_torus (Complex.continuous_re.comp (continuous_boxFejer φ n))
    exact hi.lintegral_lt_top⟩⟩

private theorem fejerMeasure_moment {φ : (d → ℤ) → ℂ} (hφ : IsLatticePositiveType φ) (n : ℕ)
    (k : d → ℤ) :
    latticeMoment (fejerMeasure φ n) k = ((boxOverlap (n+1) k : ℝ) : ℂ)*φ k := by
  unfold latticeMoment
  change (∫ z, mFourier k z ∂((torusHaar d).withDensity (fejerDensity φ n))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_fejerDensity φ n)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _]
  simp_rw [fejerDensity, ENNReal.toReal_ofReal (boxFejer_re_nonneg hφ n _),
    Complex.real_smul, boxFejer_ofReal_re hφ n]
  exact integral_boxFejer_mFourier φ n k

end TruthMines.Core.Analysis.Herglotz
