/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.UnitaryCommutant
public import Mathlib.Analysis.Complex.Circle

/-! # Normalized Haar probability on the full unitary group

Positive-rank U(N) is compact as a continuous surjective image of
the actual circle times the existing actual special-unitary group.
This uses its genuine scalar-times-SU decomposition rather than
a second auxiliary matrix group.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open BigOperators Matrix Finset _root_.MeasureTheory Set Metric
open scoped Matrix
variable {N : ℕ}

/-- The actual compact unitary matrix group. -/
abbrev UN (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

private def phaseTimesSUN (p : Circle × SUN N) : UN N := ⟨(p.1:ℂ) • p.2.val, by
  have hu : p.2.val*p.2.valᴴ=1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp p.2.prop).1
  have hz : (p.1:ℂ)*star (p.1:ℂ)=1 := by
    rw [complex_mul_star_eq_norm_sq,Circle.norm_coe]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,hu,hz,one_smul]⟩

private theorem continuous_phaseTimesSUN : Continuous (phaseTimesSUN (N:=N)) := by
  exact ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private theorem phaseTimesSUN_surjective (hN : 0<N) :
    Function.Surjective (phaseTimesSUN (N:=N)) := by
  intro U
  obtain ⟨z,g,hz,hU⟩ := SUNSchurWeingarten.scalar_times_sun hN U.prop
  let w : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  exact ⟨(w,g),Subtype.ext hU.symm⟩

instance instCompactSpaceUN (N : ℕ) [NeZero N] : CompactSpace (UN N) := by
  have hc := isCompact_univ.image (continuous_phaseTimesSUN (N:=N))
  rw [Set.image_univ,Set.range_eq_univ.mpr (phaseTimesSUN_surjective (NeZero.pos N))] at hc
  exact ⟨hc⟩

instance instIsTopologicalGroupUN (N : ℕ) : IsTopologicalGroup (UN N) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

noncomputable instance instMeasurableSpaceUN (N : ℕ) : MeasurableSpace (UN N) :=
  borel (UN N)

instance instBorelSpaceUN (N : ℕ) : BorelSpace (UN N) := ⟨rfl⟩

/-- The normalization set for Haar probability on the full unitary
matrix group. -/
def unUniv (N : ℕ) [NeZero N] : TopologicalSpace.PositiveCompacts (UN N) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Normalized Haar probability on the actual U(N). -/
def unHaar (N : ℕ) [NeZero N] : Measure (UN N) := Measure.haarMeasure (unUniv N)

instance instIsProbabilityMeasureUNHaar (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (unHaar N) := ⟨Measure.haarMeasure_self⟩

instance instIsHaarMeasureUNHaar (N : ℕ) [NeZero N] :
    Measure.IsHaarMeasure (unHaar N) := Measure.isHaarMeasure_haarMeasure (unUniv N)

end TruthMines.Core.MeasureTheory.GaugeTheory
