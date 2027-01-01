/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicPolynomialAverages
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonDeterminantBounds
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonChiralDeterminant
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ExternalPartitionMaximum
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredDeterminant
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized compact angular measure and determinant bounds

The probability product of the literal uniform angle intervals agrees
with the normalized Lebesgue box appearing in the frozen statement.
The native Wilson singular-value estimates are then pointwise estimates
for the frozen real determinant weights, including their harmonic
zero-mode averages.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Matrix Finset MeasureTheory Set Filter
open scoped BigOperators ENNReal ComplexConjugate Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

section AngleMeasure
variable {ι : Type*} [Fintype ι]

theorem fullAngleProduct_eq_scaled_box :
    fullAngleProduct ι = (ENNReal.ofReal ((2 * Real.pi)⁻¹)) ^ Fintype.card ι •
      (volume : Measure (ι → ℝ)).restrict (Set.pi Set.univ fun _ : ι => Set.Ico 0 (2 * Real.pi)) := by
  classical
  unfold fullAngleProduct
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.restrict_apply (.univ_pi hs),
    ← Set.pi_inter_distrib, MeasureTheory.volume_pi_pi]
  simp_rw [fullAngleMeasure, Measure.smul_apply, Measure.restrict_apply (hs _), smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- The normalization coincides with the literal Lebesgue box in the frozen statement. -/
theorem fullAngleProduct_integral_real (f : (ι → ℝ) → ℝ) :
    (∫ θ, f θ ∂fullAngleProduct ι) =
      ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
        ∫ θ in Set.pi Set.univ (fun _ : ι => Set.Ico 0 (2 * Real.pi)), f θ := by
  rw [fullAngleProduct_eq_scaled_box, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, inv_pow]

theorem fullAngleProduct_integrable_of_continuous_bound
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) (hB : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Integrable f (fullAngleProduct ι) := by
  obtain ⟨B, hB⟩ := hB
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

end AngleMeasure

section Wilson
variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
/-- The actual antiperiodic links have unit modulus, including wrapping links. -/
theorem compactHaar_antiperiodic_unit (e₀ : ℝ) (A : NoncompactGaugeConfig L) (p : Link4D L) :
    star (antiperiodicLinks e₀ A p) * antiperiodicLinks e₀ A p = 1 := by
  unfold antiperiodicLinks
  rw [star_mul, antiperiodicSign_star]
  calc
    _ = (antiperiodicSign p.1 p.2)^2 *
        (star (linkU1 e₀ A p.1 p.2) * linkU1 e₀ A p.1 p.2) := by ring
    _ = 1 := by rw [antiperiodicSign_sq, linkU1_star_mul, mul_one]

/-- The frozen even-flavor real Wilson weight is the even modulus power. -/
theorem wilson_even_weight_norm (Nf : ℕ) (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    ((wilsonDiracMatrix L κ e₀ A).det ^ (2 * Nf)).re =
      ‖(wilsonDiracMatrix L κ e₀ A).det‖ ^ (2 * Nf) := by
  rw [← wilsonDiracMatrix_det_real κ e₀ A, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs, ← abs_pow]
  exact (abs_of_nonneg (by rw [pow_mul]; positivity)).symm

theorem wilson_even_weight_upper (Nf : ℕ) (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    ((wilsonDiracMatrix L κ e₀ A).det ^ (2 * Nf)).re ≤
      (1 + 8 * |κ|) ^ (8 * Nf * Fintype.card (Site4D L)) := by
  rw [wilson_even_weight_norm, wilsonDiracMatrix_eq_linkMatrix]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (wilsonLinkMatrix_det_norm_upper κ (antiperiodicLinks e₀ A)
      (compactHaar_antiperiodic_unit e₀ A)) (2 * Nf)
  rw [← pow_mul] at h
  convert h using 1; ring

theorem wilson_even_weight_subcritical_lower (Nf : ℕ) (κ e₀ : ℝ)
    (hκ : |κ| < 1/8) (A : NoncompactGaugeConfig L) :
    ((1 - 8 * |κ|)^2) ^ (4 * Nf * Fintype.card (Site4D L)) ≤
      ((wilsonDiracMatrix L κ e₀ A).det ^ (2 * Nf)).re := by
  rw [wilson_even_weight_norm, wilsonDiracMatrix_eq_linkMatrix]
  have h := pow_le_pow_left₀ (pow_nonneg (by linarith [hκ]) _)
    (wilsonLinkMatrix_det_norm_lower κ (antiperiodicLinks e₀ A)
      (compactHaar_antiperiodic_unit e₀ A) hκ) (2 * Nf)
  simpa only [← pow_mul, mul_assoc, mul_left_comm, mul_comm] using h

theorem wilsonCompactHaarPartition_subcritical_lower (Nf : ℕ) (κ : ℝ) (hκ : |κ| < 1/8) :
    ((1-8*|κ|)^2)^(4*Nf*Fintype.card (Site4D L)) ≤
      wilsonCompactHaarPartition L (2*Nf) κ := by
  rw [wilsonCompactHaarPartition, ← fullAngleProduct_integral_real]
  let f := wilsonFermionWeight (L := L) (2*Nf) κ 1
  have hf : Integrable f (fullAngleProduct (Link4D L)) :=
    fullAngleProduct_integrable_of_continuous_bound
      (continuous_wilsonFermionWeight (2*Nf) κ 1) (wilsonFermionWeight_bounded (2*Nf) κ 1)
  have hm := integral_mono (integrable_const (((1-8*|κ|)^2)^(4*Nf*Fintype.card (Site4D L)))) hf
    (fun A => wilson_even_weight_subcritical_lower Nf κ 1 hκ A)
  simpa [f, wilsonFermionWeight] using hm

theorem wilsonZeroModeAverage_upper (Nf : ℕ) (κ : ℝ) :
    wilsonZeroModeAverage L (2*Nf) κ ≤ (1+8*|κ|)^(8*Nf*Fintype.card (Site4D L)) := by
  unfold wilsonZeroModeAverage
  have he := fullAngleProduct_integral_real (ι := Fin 4) (fun φ =>
    ((wilsonDiracMatrix L κ 1 (fun p => φ p.2 / (L p.2 : ℝ))).det ^ (2 * Nf)).re)
  simp only [Fintype.card_fin] at he
  rw [← he]
  let A : (Fin 4 → ℝ) → NoncompactGaugeConfig L := fun φ p => φ p.2 / (L p.2 : ℝ)
  have hA : Continuous A := by unfold A; fun_prop
  let f := fun φ => wilsonFermionWeight (L := L) (2*Nf) κ 1 (A φ)
  have hf : Integrable f (fullAngleProduct (Fin 4)) := by
    obtain ⟨B, hB⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ 1
    exact fullAngleProduct_integrable_of_continuous_bound
      ((continuous_wilsonFermionWeight (2*Nf) κ 1).comp hA) ⟨B, fun φ => hB (A φ)⟩
  have hm := integral_mono hf (integrable_const ((1+8*|κ|)^(8*Nf*Fintype.card (Site4D L))))
    (fun φ => wilson_even_weight_upper Nf κ 1 (A φ))
  simpa [f, A, wilsonFermionWeight] using hm

end Wilson

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
