/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The weighted angular integral and its native closed mean-zero subspace -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ

/-- The closed fundamental polar rectangle. -/
def polarRectangle : Set Plane := Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) Real.pi

/-- Its genuine open nonpolar rectangle. -/
def polarInterior : Set Plane := Ioo (0:ℝ) Real.pi ×ˢ Ioo (0:ℝ) Real.pi

theorem polarInterior_subset_rectangle : polarInterior ⊆ polarRectangle :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem polarRectangle_compact : IsCompact polarRectangle := isCompact_Icc.prod isCompact_Icc

theorem polarInterior_isOpen : IsOpen polarInterior := isOpen_Ioo.prod isOpen_Ioo

/-- The zonal product-sphere density with the constant volume factors removed. -/
def angularWeight (i j : ℕ) (z : Plane) : ℝ := Real.sin z.1^i * Real.sin z.2^j

theorem angularWeight_continuous (i j : ℕ) : Continuous (angularWeight i j) := by
  unfold angularWeight
  fun_prop

theorem angularWeight_nonneg (i j : ℕ) {z : Plane} (hz : z ∈ polarRectangle) :
    0 ≤ angularWeight i j z := by
  exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.1.1 hz.1.2) _)
    (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2) _)

theorem angularWeight_pos (i j : ℕ) {z : Plane} (hz : z ∈ polarInterior) :
    0 < angularWeight i j z := by
  exact mul_pos (pow_pos (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2) _)
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2) _)

/-- The ordinary weighted two-dimensional integral over the polar
rectangle. Its equality to the iterated interval integral is proved below. -/
def angularIntegral (i j : ℕ) (f : Plane → ℝ) : ℝ :=
  ∫ z in polarRectangle, angularWeight i j z * f z

private theorem angularIntegrable (i j : ℕ) {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn (fun z => angularWeight i j z * f z) polarRectangle :=
  ((angularWeight_continuous i j).mul hf).continuousOn.integrableOn_compact polarRectangle_compact

theorem angularIntegral_eq_iterated (i j : ℕ) {f : Plane → ℝ} (hf : Continuous f) :
    angularIntegral i j f =
      ∫ x in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..Real.pi, Real.sin x^i*Real.sin y^j*f (x,y) := by
  change (∫ z in (Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) Real.pi), angularWeight i j z * f z ∂((volume : Measure ℝ).prod volume)) = _
  rw [← Measure.prod_restrict]
  have h := angularIntegrable i j hf
  change Integrable (fun z => angularWeight i j z * f z) (((volume : Measure ℝ).prod volume).restrict (Icc 0 Real.pi ×ˢ Icc 0 Real.pi)) at h
  rw [← Measure.prod_restrict] at h
  rw [integral_prod _ h]
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  rfl

theorem angularIntegral_swap (i j : ℕ) {f : Plane → ℝ} :
    angularIntegral j i (fun z => f (z.2,z.1)) = angularIntegral i j f := by
  change (∫ z in (Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) Real.pi), angularWeight j i z * f (z.2,z.1) ∂((volume : Measure ℝ).prod volume)) =
    (∫ z in (Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) Real.pi), angularWeight i j z*f z ∂((volume : Measure ℝ).prod volume))
  rw [← setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Icc 0 Real.pi) (Icc 0 Real.pi) (fun z => angularWeight i j z*f z)]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [angularWeight, Prod.swap]
  ring

theorem angularIntegral_add (i j : ℕ) {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angularIntegral i j (fun z => f z+g z) = angularIntegral i j f + angularIntegral i j g := by
  simp only [angularIntegral, mul_add]
  exact integral_add (angularIntegrable i j hf) (angularIntegrable i j hg)

theorem angularIntegral_smul (i j : ℕ) (c : ℝ) (f : Plane → ℝ) :
    angularIntegral i j (fun z => c*f z) = c*angularIntegral i j f := by
  unfold angularIntegral
  simp_rw [mul_left_comm (angularWeight i j _) c]
  exact integral_const_mul c _

theorem angularIntegral_sub (i j : ℕ) {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angularIntegral i j (fun z => f z-g z) = angularIntegral i j f - angularIntegral i j g := by
  simp only [angularIntegral, mul_sub]
  exact integral_sub (angularIntegrable i j hf) (angularIntegrable i j hg)

theorem angularIntegral_nonneg (i j : ℕ) {f : Plane → ℝ} (hf : ∀ z ∈ polarRectangle, 0 ≤ f z) :
    0 ≤ angularIntegral i j f := by
  unfold angularIntegral
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (polarRectangle_compact.isClosed.measurableSet)] with z hz
  exact mul_nonneg (angularWeight_nonneg i j hz) (hf z hz)

/-- A continuous nonnegative function with zero weighted integral vanishes
throughout the genuine open polar rectangle, where the density is positive. -/
theorem angularIntegral_eq_zero_of_nonneg (i j : ℕ) {f : Plane → ℝ} (hf : Continuous f)
    (hn : ∀ z ∈ polarRectangle, 0 ≤ f z) (hzero : angularIntegral i j f = 0) :
    EqOn f 0 polarInterior := by
  have hnn : 0 ≤ᵐ[volume.restrict polarRectangle] (fun z => angularWeight i j z*f z) := by
    filter_upwards [ae_restrict_mem (polarRectangle_compact.isClosed.measurableSet)] with z hz
    exact mul_nonneg (angularWeight_nonneg i j hz) (hn z hz)
  have h := (integral_eq_zero_iff_of_nonneg_ae hnn (angularIntegrable i j hf)).1 hzero
  have hh : (fun z => angularWeight i j z*f z) =ᵐ[volume.restrict polarInterior] 0 :=
    ae_mono (Measure.restrict_mono polarInterior_subset_rectangle le_rfl) h
  have he := Measure.eqOn_open_of_ae_eq hh polarInterior_isOpen
    ((angularWeight_continuous i j).mul hf).continuousOn continuous_const.continuousOn
  intro z hz
  exact (mul_eq_zero.mp (he hz)).resolve_left (angularWeight_pos i j hz).ne'

/-- Total positive mass of the actual angle weight. -/
def angularMass (i j : ℕ) : ℝ := angularIntegral i j (fun _ => 1)

theorem angularMass_pos (i j : ℕ) : 0 < angularMass i j := by
  have hh : 0 ≤ angularMass i j := angularIntegral_nonneg i j (fun _ _ => zero_le_one)
  refine hh.lt_of_ne ?_
  intro he
  have hz : (Real.pi/2,Real.pi/2) ∈ polarInterior :=
    ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  have h := angularIntegral_eq_zero_of_nonneg i j continuous_const
    (fun _ _ => zero_le_one) he.symm hz
  norm_num at h

/-- Normalized ordinary weighted mean, bounded by the supremum norm. -/
def angularMeanCLM {m : ℕ} {α : ℝ≥0} (i j : ℕ) : EvenPeriodic2 m α →L[ℝ] ℝ :=
  ({ toFun := fun u => angularIntegral i j u / angularMass i j
     map_add' := by
       intro u v
       rw [show ((u+v : EvenPeriodic2 m α) : Plane → ℝ) = fun z => u z+v z from
         funext (EvenPeriodic2.add_apply u v), angularIntegral_add i j u.contDiff.continuous v.contDiff.continuous, add_div]
     map_smul' := by
       intro c u
       rw [show ((c • u : EvenPeriodic2 m α) : Plane → ℝ) = fun z => c*u z from
         funext (EvenPeriodic2.smul_apply c u), angularIntegral_smul, smul_eq_mul]
       simp only [RingHom.id_apply]
       ring } : EvenPeriodic2 m α →ₗ[ℝ] ℝ).mkContinuous 1 (by
    intro u
    change ‖angularIntegral i j u / angularMass i j‖ ≤ 1*‖u‖
    rw [one_mul, Real.norm_eq_abs, abs_div, abs_of_pos (angularMass_pos i j)]
    apply (div_le_iff₀ (angularMass_pos i j)).2
    rw [← Real.norm_eq_abs, angularIntegral, angularMass, angularIntegral, ← integral_const_mul]
    have h := (angularIntegrable i j (f := fun _ => 1) continuous_const).const_mul ‖u‖
    exact norm_integral_le_of_norm_le h (by
      filter_upwards [ae_restrict_mem polarRectangle_compact.isClosed.measurableSet] with z hz
      rw [norm_mul, Real.norm_of_nonneg (angularWeight_nonneg i j hz), mul_one, mul_comm ‖u‖]
      exact mul_le_mul_of_nonneg_left (u.val.norm_apply_le z) (angularWeight_nonneg i j hz)))

@[simp] theorem angularMeanCLM_apply {m : ℕ} {α : ℝ≥0} (i j : ℕ) (u : EvenPeriodic2 m α) :
    angularMeanCLM i j u = angularIntegral i j u / angularMass i j := rfl

theorem angularMean_eq_zero_iff {m : ℕ} {α : ℝ≥0} (i j : ℕ) (u : EvenPeriodic2 m α) :
    angularMeanCLM i j u = 0 ↔ angularIntegral i j u = 0 := by
  rw [angularMeanCLM_apply, div_eq_zero_iff, or_iff_left (angularMass_pos i j).ne']

/-- The literal weighted mean-zero space, a closed subspace of the
ordinary even periodic Hölder Banach space. -/
abbrev AngularMeanZero (m : ℕ) (α : ℝ≥0) (i j : ℕ) :=
  ↥((angularMeanCLM (m := m) (α := α) i j).ker)

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
