/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.JointBalls

/-!
# Fourier inversion for the annulus of units
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

@[expose] public def annulus : Set (LocalField v) :=
  (lattice v 0 : Set (LocalField v)) \ lattice v (-1)

public lemma nextLattice : (lattice v (-1) : Set (LocalField v)) ⊆ lattice v 0 := by
  intro z hz
  exact (mem_lattice_iff v 0 z).mpr (((mem_lattice_iff v (-1) z).mp hz).trans
    ((step_cmp v _ _).mpr (by decide)))

public lemma annulus_measurable : MeasurableSet (annulus v) :=
  (lattice_measurable v _).diff (lattice_measurable v _)

public lemma annulus_finite : IsFiniteMeasure ((unitAdditiveHaar v).restrict (annulus v)) :=
  isFiniteMeasure_restrict.mpr (ne_of_lt (lt_of_le_of_lt
    (measure_mono (show annulus v ⊆ lattice v 0 from Set.sdiff_subset))
    (by rw [cutoff_mass]; exact ENNReal.ofReal_lt_top)))

public lemma annulus_lift {t : LocalField v} (ht : t ∈ annulus v) :
    ∃ z : Angular v, z.val.val = t := by
  have ho : ¬ ‖t‖ ≤ v.step ^ (-1 : ℤ) :=
    fun h => ht.2 ((mem_lattice_iff v _ t).mpr h)
  have hp := (mem_lattice_iff v 0 t).mp ht.1
  have hn : t ≠ 0 := by
    intro he
    exact ho (by rw [he,norm_zero]; exact (zpow_pos v.step_pos _).le)
  let z := Units.mk0 t hn
  refine ⟨⟨z,(Place.mem_subgroup_fin v _).mpr ?_⟩,rfl⟩
  change ¬ ‖z.val‖ ≤ _ at ho
  change ‖z.val‖ ≤ _ at hp
  rw [v.norm_eq,step_cmp] at ho hp
  rw [v.norm_eq,show -v.ord z = 0 by omega,zpow_zero]

public lemma annulus_transform (ξ : Scale v) (l : LocalField v) :
    (∫ t in annulus v, phase v ξ (l*t) ∂unitAdditiveHaar v) =
      (if ‖l‖ ≤ 1 then 1 else 0) -
      (if ‖l‖ * v.step ^ (-1 : ℤ) ≤ 1 then (q v)⁻¹ else 0) := by
  have h : IntegrableOn (fun t => phase v ξ (l*t))
      (lattice v 0 : Set (LocalField v)) (unitAdditiveHaar v) := by
    have : IsFiniteMeasure ((unitAdditiveHaar v).restrict (lattice v 0)) :=
      isFiniteMeasure_restrict.mpr (by rw [cutoff_mass]; exact ENNReal.ofReal_ne_top)
    exact (integrable_const (1 : ℝ)).mono'
      ((phase_continuous v ξ).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (phase_norm v ξ _).le)
  rw [annulus,setIntegral_sdiff (lattice_measurable v _) h (nextLattice v),
    ball_transform,ball_transform,zpow_zero,zpow_zero,mul_one,zpow_neg_one,zpow_neg_one]

public lemma annulus_volume (ξ : Scale v) :
    ((unitAdditiveHaar v).real (annulus v) : ℂ) = 1 - (q v)⁻¹ := by
  simpa [Complex.real_smul] using annulus_transform v ξ 0

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
