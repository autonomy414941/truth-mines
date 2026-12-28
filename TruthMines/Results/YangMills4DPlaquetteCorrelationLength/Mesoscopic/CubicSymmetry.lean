module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Momentum
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Cubic symmetry of the axial Maxwell integral

Averaging over the three rotations of the spatial axes replaces the
numerator by two thirds of the spatial symbol. This removes the apparent
directional singularity at zero before taking the scaling limit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open scoped Real

/-- Radial in the lattice symbol, and defined at zero with its continuous value. -/
def reduced (n : ℕ) (p : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (spatialSymbol p) / Real.sqrt (4 + spatialSymbol p) *
    maxwellTimeBase (spatialSymbol p) ^ n

private def cyc : Equiv.Perm (Fin 3) := Equiv.addRight 1

private def rot := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) cyc

private theorem rot_eval (p : Fin 3 → ℝ) (i : Fin 3) : rot p (cyc i) = p i :=
  MeasurableEquiv.piCongrLeft_apply_apply cyc (β := fun _ => ℝ) p i

private theorem rot_zero (p : Fin 3 → ℝ) : rot p 0 = p 2 := rot_eval p 2
private theorem rot_one (p : Fin 3 → ℝ) : rot p 1 = p 0 := rot_eval p 0
private theorem rot_two (p : Fin 3 → ℝ) : rot p 2 = p 1 := rot_eval p 1

private theorem rot_symbol (p : Fin 3 → ℝ) : spatialSymbol (rot p) = spatialSymbol p := by
  simp only [spatialSymbol, Fin.sum_univ_three, rot_zero, rot_one, rot_two]
  ring

private theorem rot_zone (p : Fin 3 → ℝ) : rot p ∈ zone ↔ p ∈ zone := by
  constructor
  · intro h
    exact ⟨fun i => (rot_eval p i) ▸ h.1 (cyc i), fun i => (rot_eval p i) ▸ h.2 (cyc i)⟩
  · intro h
    constructor
    · intro i
      obtain ⟨j, rfl⟩ := cyc.surjective i
      exact (rot_eval p j).symm ▸ h.1 j
    · intro i
      obtain ⟨j, rfl⟩ := cyc.surjective i
      exact (rot_eval p j).symm ▸ h.2 j

private theorem rot_volume : MeasurePreserving rot volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) cyc

private theorem rotate_int (f : (Fin 3 → ℝ) → ℝ) :
    (∫ p in zone, f (rot p)) = ∫ p in zone, f p := by
  have h : zone.indicator (fun p => f (rot p)) = zone.indicator f ∘ rot := by
    funext p
    by_cases hp : p ∈ zone
    · rw [Set.indicator_of_mem hp, Function.comp_apply, Set.indicator_of_mem ((rot_zone p).mpr hp)]
    rw [Set.indicator_of_notMem hp, Function.comp_apply,
      Set.indicator_of_notMem (mt (rot_zone p).mp hp)]
  have hm : MeasurableSet zone := measurableSet_Icc
  rw [← integral_indicator hm, ← integral_indicator hm, h]
  exact rot_volume.integral_comp rot.measurableEmbedding _

private theorem orbit (n : ℕ) (p : Fin 3 → ℝ) :
    freeMaxwellIntegrand n p + freeMaxwellIntegrand n (rot p) +
      freeMaxwellIntegrand n (rot (rot p)) = 2 * reduced n p := by
  simp only [freeMaxwellIntegrand, reduced, rot_symbol, rot_zero, rot_one, rot_two]
  by_cases h : spatialSymbol p = 0
  · simp [h]
  simp only [ite_eq_right h]
  have hpos := (spatialSymbol_nonneg p).lt_of_ne (Ne.symm h)
  have hs : 0 < Real.sqrt (spatialSymbol p) := Real.sqrt_pos.mpr hpos
  have hh : 0 < Real.sqrt (4 + spatialSymbol p) := by positivity
  have he : spatialModeLambda (p 0) + spatialModeLambda (p 1) + spatialModeLambda (p 2) =
      Real.sqrt (spatialSymbol p) ^ 2 := by
    rw [Real.sq_sqrt hpos.le, spatialSymbol, Fin.sum_univ_three]
  rw [Real.sqrt_mul hpos.le]
  field_simp
  linear_combination 2 * (maxwellTimeBase (spatialSymbol p)) ^ n * he

/-- The axial propagator as an integral of the reduced kernel over the cube. -/
theorem propagator_reduced (n : ℕ) :
    freeMaxwellAxialPropagator n =
      ((2 * π) ^ 3)⁻¹ * (2 / 3) * ∫ p in zone, reduced n p := by
  let f := freeMaxwellIntegrand n
  have hi : IntegrableOn f zone := (continuous_freeMaxwellIntegrand n).continuousOn.integrableOn_compact
    isCompact_Icc
  have hrot {g : (Fin 3 → ℝ) → ℝ} (hg : IntegrableOn g zone) :
      IntegrableOn (fun p => g (rot p)) zone := by
    have hm : MeasurableSet zone := measurableSet_Icc
    rw [← integrable_indicator_iff hm] at hg ⊢
    have he : zone.indicator (fun p => g (rot p)) = zone.indicator g ∘ rot := by
      funext p
      by_cases hp : p ∈ zone
      · rw [Set.indicator_of_mem hp, Function.comp_apply, Set.indicator_of_mem ((rot_zone p).mpr hp)]
      rw [Set.indicator_of_notMem hp, Function.comp_apply,
        Set.indicator_of_notMem (mt (rot_zone p).mp hp)]
    rw [he]
    exact rot_volume.integrable_comp_of_integrable hg
  have hr := hrot hi
  have he : (∫ p in zone, f p + f (rot p) + f (rot (rot p))) =
      ∫ p in zone, 2 * reduced n p :=
    integral_congr_ae (Eventually.of_forall (orbit n))
  rw [integral_add (f := fun p => f p + f (rot p)) (hi.add hr) (hrot hr), integral_add hi hr, rotate_int (fun p => f (rot p)),
    rotate_int f, integral_const_mul] at he
  change ((2 * π) ^ 3)⁻¹ * (∫ p in zone, f p) = _
  linear_combination ((2 * π) ^ 3)⁻¹ / 3 * he

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
