/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicGaussianLimit
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp

/-!
# Exact normalization and angular dilation of the genuine regulator

The pre-existing diagonal Gaussian integral of the Core is applied
after a finite-index equivalence. Dilation by the physical coupling
changes the positive mode coefficient by its inverse square. No
distributional integration or new probability law is assumed.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {ι : Type*} [Fintype ι]

theorem diagonalModeDensity (a : ι → ℝ) (ha : ∀ i, 0<a i) :
    (volume : Measure (ι→ℝ)).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-∑ i, a i*x i^2))) =
        ENNReal.ofReal (∏ i, normalModeMass (a i)) • Measure.pi (fun i ↦ normalModeMeasure (a i)) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let T := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  have hT : MeasurePreserving T := volume_measurePreserving_piCongrLeft _ e
  have hP : MeasurePreserving T (Measure.pi fun j ↦ normalModeMeasure (a (e j)))
      (Measure.pi fun i ↦ normalModeMeasure (a i)) :=
    measurePreserving_piCongrLeft (α := fun _ : ι ↦ ℝ) (fun i ↦ normalModeMeasure (a i)) e
  have hQ (y : Fin (Fintype.card ι)→ℝ) :
      (∑ i : ι, a i*(T y i)^2)=∑ j, a (e j)*y j^2 := by
    rw [← Equiv.sum_comp e (fun i ↦ a i*(T y i)^2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : T y (e j)=y j := by simp [T,MeasurableEquiv.piCongrLeft]
    rw [h]
  ext s hs
  rw [withDensity_apply _ hs,Measure.smul_apply]
  have h := gaussian_lintegral_from_modes T hT (fun j ↦ a (e j)) (fun j ↦ (ha _).le)
    (fun x ↦ ∑ i, a i*x i^2) hQ s hs (fun _ ↦ 1) measurable_const
  simp only [mul_one,lintegral_const,Measure.restrict_apply_univ] at h
  rw [e.prod_comp (fun i ↦ normalModeMass (a i))] at h
  rw [← hP.map_eq,Measure.map_apply T.measurable hs]
  simpa only [one_mul,smul_eq_mul] using h

theorem normalModeMeasure_dilate (a e : ℝ) (ha : 0<a) (he : 0<e) :
    (normalModeMeasure a).map (fun x ↦ e*x) = normalModeMeasure (a/e^2) := by
  have h : 0<a/e^2 := div_pos ha (sq_pos_of_pos he)
  rw [normalModeMeasure,dite_eq_left ha,gaussianReal_map_const_mul,mul_zero,
    normalModeMeasure,dite_eq_left h]
  congr 1
  apply NNReal.eq
  change e^2*(2*a)⁻¹ = (2*(a/e^2))⁻¹
  field_simp [ha.ne',he.ne']

theorem spreadingModeMeasure_dilate (a : ι→ℝ) (ha : ∀ i, 0<a i) (e : ℝ) (he : 0<e) (n : ℕ) :
    (spreadingModeMeasure a n).map (fun x i ↦ e*x i) =
      spreadingModeMeasure (fun i ↦ a i/e^2) n := by
  unfold spreadingModeMeasure
  have hSF (i : ι) : SigmaFinite ((normalModeMeasure (spreadingModeCoefficient a n i)).map (fun x : ℝ ↦ e*x)) := by
    rw [normalModeMeasure_dilate _ e (spreadingModeCoefficient_pos a ha n i) he]
    infer_instance
  rw [Measure.pi_map_pi (f := fun _ : ι ↦ fun x : ℝ ↦ e*x)
    (fun i ↦ (measurable_const.mul measurable_id).aemeasurable)]
  congr 1
  funext i
  rw [normalModeMeasure_dilate _ e (spreadingModeCoefficient_pos a ha n i) he]
  congr 1
  unfold spreadingModeCoefficient
  have hn : ((n+1:ℕ):ℝ)≠0 := by positivity
  field_simp [he.ne',hn]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
