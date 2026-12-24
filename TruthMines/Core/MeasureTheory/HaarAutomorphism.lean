/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # Exact Haar transport under involutive group automorphisms -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open _root_.MeasureTheory _root_.MeasureTheory.Measure Topology
open scoped NNReal
namespace TruthMines.Core.MeasureTheory.HaarAutomorphism

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
/-- An involutive continuous group automorphism preserves every Haar measure. -/
theorem map_involutive_group_haar (μ : Measure G) [μ.IsHaarMeasure] (e : G ≃ₜ* G)
    (h : Function.Involutive e) : μ.map e = μ := by
  let : μ.Regular := by
    rw [isMulLeftInvariant_eq_smul μ haar]
    infer_instance
  have he : e.trans e = ContinuousMulEquiv.refl G := by ext x; exact h x
  have hsq : mulEquivHaarChar e * mulEquivHaarChar e = 1 := by
    rw [← mulEquivHaarChar_trans, he, mulEquivHaarChar_refl]
  have hc : mulEquivHaarChar e = 1 := by
    apply NNReal.eq
    have hs := congrArg NNReal.toReal hsq
    simp only [NNReal.coe_one, NNReal.coe_mul] at hs
    exact (mul_self_inj_of_nonneg (mulEquivHaarChar e).coe_nonneg zero_le_one).mp (by simpa using hs)
  simpa only [hc,one_smul] using mulEquivHaarChar_smul_map μ e

end TruthMines.Core.MeasureTheory.HaarAutomorphism
