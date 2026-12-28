module

public import TruthMines.Results.FiveBody.BinaryVolume

/-!
# Momentum and displacement windows of a third particle

The angular restriction can be integrated first over velocity, including
the slow regime, or first over position when the velocity has to aim at a
specified exterior object.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace

lemma volume_messenger {D U B : ℝ} (hD : 0 < D) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (s : Set PairPhase) (hs : MeasurableSet s)
    (hh : ∀ y p, (y,p) ∈ s → D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D ∧ ‖p‖ ≤ U ∧ ‖spin y p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (256*D*U*B^2) := by
  let t := {y : Space | D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D}
  have hm : MeasurableSet t := (measurableSet_le measurable_const
    continuous_norm.measurable).inter (measurableSet_le continuous_norm.measurable measurable_const)
  rw [show 256*D*U*B^2 = 8*D^3 * (8*(B/(D/2))*(B/(D/2))*U) by field_simp; ring]
  refine slice_bound hs hm (by positivity) (by positivity)
    (volume_bounded hD.le t (fun _ h => h.2))
    (fun y p h => ⟨(hh y p h).1,(hh y p h).2.1⟩) ?_
  intro y hy
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hy.1)
  refine (volume_spin_tube hn 0 hU hB _ (fun p h =>
    ⟨(hh y p h).2.2.1,by simpa using (hh y p h).2.2.2⟩)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  gcongr <;> exact hy.1

/-- Aiming forces the momentum p to a tube about an affine line in direction e.
For each such momentum the spin restriction cuts down the displacement y. -/
lemma volume_aimed {D U B J : ℝ} {e : Space} (he : ‖e‖ = 1) (a : Space)
    (hD : 0 ≤ D) (hU : 0 < U) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (s : Set PairPhase) (hs : MeasurableSet s)
    (hh : ∀ y p, (y,p) ∈ s → ‖y‖ ≤ D ∧ U/2 ≤ ‖p‖ ∧ ‖p‖ ≤ U ∧
      ‖spin e p - a‖ ≤ J ∧ ‖spin y p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (256*D*B^2*J^2/U) := by
  let t := {p : Space | U/2 ≤ ‖p‖ ∧ ‖p‖ ≤ U ∧ ‖spin e p - a‖ ≤ J}
  have hm : MeasurableSet t := (measurableSet_le measurable_const
    continuous_norm.measurable).inter ((measurableSet_le continuous_norm.measurable
      measurable_const).inter (measurableSet_le
        (((continuous_spin_const e).sub continuous_const).norm.measurable) measurable_const))
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hv : volume t ≤ ENNReal.ofReal (8*J*J*U) := by
    simpa [he] using volume_spin_tube he0 a hU.le hJ t (fun p hp => hp.2)
  have hp : MeasurePreserving (Prod.swap : PairPhase → PairPhase) :=
    Measure.measurePreserving_swap
  rw [← hp.measure_preimage hs.nullMeasurableSet, show 256*D*B^2*J^2/U =
    8*J*J*U * (8*(B/(U/2))*(B/(U/2))*D) by field_simp; ring]
  refine slice_bound (hs.preimage measurable_swap) hm (by positivity) (by positivity)
    hv (fun p y h => ⟨(hh y p h).2.1,(hh y p h).2.2.1,(hh y p h).2.2.2.1⟩) ?_
  intro p hpt
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hpt.1)
  refine (volume_spin_tube hn 0 hD hB _ (fun y h =>
    ⟨(hh y p h).1,by rw [sub_zero, spin_swap, norm_neg]; exact (hh y p h).2.2.2.2⟩)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  gcongr <;> exact hpt.1

/-- Convert a near intersection in the backward linear approximation to the
single measurable tube test used above. -/
lemma aim_of_flight {X u p : Space} (hX : X ≠ 0) {lam τ E : ℝ} (hlam : lam ≠ 0)
    (ht : 0 < τ) (h : ‖X - τ • (u + lam • p)‖ ≤ E) :
    ‖spin (normalize X) p - spin (normalize X) ((-lam⁻¹) • u)‖ ≤ E / (τ * |lam|) := by
  let e := normalize X
  have hz : spin e X = 0 := by
    unfold e NormedSpace.normalize
    rw [spin_smul_left]
    have : spin X X = 0 := by unfold spin; rw [cross_self]; rfl
    rw [this, smul_zero]
  have hu : ‖e‖ = 1 := norm_normalize_eq_one_iff.mpr hX
  have hs : ‖spin e (X - τ • (u + lam • p))‖ ≤ E :=
    (norm_spin_le _ _).trans (by rwa [hu, one_mul])
  have heq : u + lam • p = lam • (p - (-lam⁻¹) • u) := by
    rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hlam, neg_smul, one_smul,
      sub_neg_eq_add, add_comm]
  rw [heq, spin_sub, hz, zero_sub, norm_neg, spin_smul_right, spin_smul_right,
    spin_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos ht, ← mul_assoc] at hs
  exact (le_div_iff₀' (by positivity)).mpr hs

end TruthMines.FiveBody
