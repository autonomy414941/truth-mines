/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualHolonomyHalfKernel
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombHolonomyCoordinate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The physical cut scalar is exactly the common angular integral

With the other Coulomb coordinates fixed, the common real scalar
ranges over its actual half-holonomy interval. Rescaling gives the
two-cut angle projection, including any fixed external field.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem fullHalfCoulombLinks_eraseScalar (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) (p : Link4D L) :
    fullHalfCoulombLinks α M hL hM d p =
      zeroScalarHalfLinks α M hL hM d p + if AxisCrossingLink α M p then d.2.2 else 0 := by
  have h := sliceLinkField_eraseScalar α M (halvesToSliceData α M hL hM d) p
  exact h

theorem periodicLinks_fullHalfCoulomb_holonomy_add (α : Fin 4) (M : ℕ)
    (hL : L α=2*M) (hM : 2≤M) (e₀ : ℝ)
    (d : CoulombHalfProduct L α M) (h : NoncompactGaugeConfig L) :
    periodicLinks e₀ (fullHalfCoulombLinks α M hL hM d+h) =
      crossingHolonomyLinks α M (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM d+h))
        (2*e₀*d.2.2) := by
  funext p
  unfold periodicLinks crossingHolonomyLinks linkU1
  rw [Pi.add_apply,fullHalfCoulombLinks_eraseScalar α M hL hM d p]
  by_cases hc : AxisCrossingLink α M p
  · rw [ite_eq_left hc,ite_eq_left hc,← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply]
    push_cast
    ring
  · simp [hc]

/-- The normalized physical holonomy interval is the normalized
angle interval, with no extension outside the original domain. -/
theorem physicalHolonomy_integral (e₀ : ℝ) (he : 0<e₀) (f : ℝ → ℂ) :
    ((Real.pi/e₀ : ℝ) : ℂ)⁻¹ * (∫ c in Set.Ico 0 (Real.pi/e₀), f (2*e₀*c)) =
      ((2*Real.pi : ℝ) : ℂ)⁻¹ * (∫ θ in (0:ℝ)..(2*Real.pi), f θ) := by
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (div_nonneg Real.pi_pos.le he.le)]
  rw [intervalIntegral.integral_comp_mul_left _ (mul_ne_zero (by norm_num) he.ne')]
  have h : 2*e₀*(Real.pi/e₀)=2*Real.pi := by field_simp
  rw [mul_zero,h,Complex.real_smul]
  push_cast
  field_simp [he.ne',Real.pi_ne_zero]

/-- The original scalar integration of the actual staggered
fermion matrix gives exactly the retained neutral kernel. -/
theorem staggeredScalar_integral_neutralKernel (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) (m e₀ : ℝ) (he : 0<e₀)
    (h : NoncompactGaugeConfig L) (hh : ∀ p, AxisCrossingLink α M p → h p=0)
    (a b : CoulombHalfData L α M) (v : Bool → TransverseZeroMean L α) (N : ℕ) :
    ((Real.pi/e₀ : ℝ) : ℂ)⁻¹ *
      (∫ c in Set.Ico 0 (Real.pi/e₀),
        (staggeredLinkMatrix m
          (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM ((a,b),(v,c))+h))).det^N) =
      neutralHalfKernel N (1/2) (staggeredFirstCut α M)
        (staggeredCrossEnabled α M) (staggeredCrossEnabled α M)
        (fun i ↦ staggeredCrossLinear α M e₀ i v)
        (staggeredIndependentHalfBlock α M hL hM m e₀ h a)
        (staggeredIndependentHalfBlock α M hL hM m e₀ (axisReflectReal α h) b) := by
  simp_rw [periodicLinks_fullHalfCoulomb_holonomy_add α M hL hM]
  change ((Real.pi/e₀ : ℝ) : ℂ)⁻¹ *
    (∫ c in Set.Ico 0 (Real.pi/e₀), (staggeredLinkMatrix m
      (crossingHolonomyLinks α M
        (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM ((a,b),(v,0))+h)) (2*e₀*c))).det^N) = _
  rw [physicalHolonomy_integral e₀ he (fun θ ↦ (staggeredLinkMatrix m
      (crossingHolonomyLinks α M
        (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM ((a,b),(v,0))+h)) θ)).det^N)]
  exact staggeredHolonomy_independentHalfKernel hEven α M hL hM m e₀ h hh ((a,b),(v,0)) N

/-- Wilson scalar integration on exactly the original interval. -/
theorem wilsonScalar_integral_neutralKernel
    (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) (κ e₀ : ℝ) (he : 0<e₀)
    (h : NoncompactGaugeConfig L) (hh : ∀ p, AxisCrossingLink α M p → h p=0)
    (a b : CoulombHalfData L α M) (v : Bool → TransverseZeroMean L α) (N : ℕ) :
    ((Real.pi/e₀ : ℝ) : ℂ)⁻¹ *
      (∫ c in Set.Ico 0 (Real.pi/e₀),
        (wilsonLinkMatrix κ
          (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM ((a,b),(v,c))+h))).det^N) =
      neutralHalfKernel N (2*κ) (wilsonFirstCut α M)
        (wilsonLeftEnabled α M) (wilsonRightEnabled α M)
        (fun i ↦ staggeredCrossLinear α M e₀ i.1 v)
        (wilsonIndependentHalfBlock α M hL hM κ e₀ h a)
        (wilsonIndependentHalfBlock α M hL hM κ e₀ (axisReflectReal α h) b) := by
  simp_rw [periodicLinks_fullHalfCoulomb_holonomy_add α M hL hM]
  change ((Real.pi/e₀ : ℝ) : ℂ)⁻¹ *
    (∫ c in Set.Ico 0 (Real.pi/e₀), (wilsonLinkMatrix κ
      (crossingHolonomyLinks α M
        (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM ((a,b),(v,0))+h)) (2*e₀*c))).det^N) = _
  rw [physicalHolonomy_integral e₀ he (fun θ ↦ (wilsonLinkMatrix κ
      (crossingHolonomyLinks α M
        (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM ((a,b),(v,0))+h)) θ)).det^N)]
  exact wilsonHolonomy_independentHalfKernel α M hL hM κ e₀ h hh ((a,b),(v,0)) N

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
