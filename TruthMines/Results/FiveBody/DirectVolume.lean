module

public import TruthMines.Results.FiveBody.PhaseVolume

/-!
# Direct occupation windows

Keep the messenger displacement and momentum fixed while integrating the
exterior coordinates. In particular the angular shift in this step can be
arbitrarily large. Integrate the binary momentum at fixed position first.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real
set_option synthInstance.maxSize 512

abbrev DirectPhase := PairPhase × (Exterior × PairPhase)

lemma direct_tolerance {o : Exterior} {y p x z : Space} {M H : ℝ}
    (htot : ‖outerSpin o + (spin x z + spin y p)‖ ≤ H)
    (hi : ‖x‖ * ‖z‖ ≤ M) : ‖outerSpin o - (-spin y p)‖ ≤ H + M := by
  rw [show outerSpin o - (-spin y p) = (outerSpin o + (spin x z + spin y p)) - spin x z by abel]
  exact (norm_sub_le _ _).trans (add_le_add htot ((norm_spin_le _ _).trans hi))

def directFactor (V Q R H r M E : ℝ) : ℝ :=
  524288 * V^3 * H^3 * Q^2 * R * (64 * M * E * π * r^2)

def directWindow (V Q R H r M E : ℝ) (t : Exterior → Space → ℝ)
    (y p : Space) (o : Exterior) (x z : Space) : Prop :=
  outerWindow V Q R (Q*V) H (-spin y p) o ∧
  ‖x‖ ≤ r ∧ ‖x‖*‖z‖ ≤ M ∧ t o x ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ t o x + E

/-- Uniform in the spin shift and the center of the binary energy shell. -/
theorem direct_volume {V Q R H r M E D U : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hM : 0 ≤ M) (hE : 0 ≤ E) (hD : 0 ≤ D) (hU : 0 ≤ U)
    {s : Set DirectPhase} (hs : MeasurableSet s)
    (t : Space → Space → Exterior → Space → ℝ)
    (ht : ∀ y p o x z, ((y,p),o,x,z) ∈ s → ‖y‖ ≤ D ∧ ‖p‖ ≤ U ∧
      directWindow V Q R H r M E (t y p) y p o x z) :
    volume s ≤ ENNReal.ofReal (64 * D^3 * U^3 * directFactor V Q R H r M E) := by
  let u := {y : Space | ‖y‖ ≤ D} ×ˢ {p : Space | ‖p‖ ≤ U}
  have hm : MeasurableSet u := (measurableSet_le continuous_norm.measurable measurable_const).prod
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hv : volume u ≤ ENNReal.ofReal (64 * D^3 * U^3) := by
    unfold u
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      show 64 * D^3 * U^3 = 8*D^3 * (8*U^3) by ring, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (volume_bounded hD _ (fun _ h => h)) (volume_bounded hU _ (fun _ h => h))
  unfold directFactor
  refine slice_bound hs hm (by positivity) (by positivity) hv ?_ ?_
  · rintro ⟨y,p⟩ ⟨o,x,z⟩ h
    exact ⟨(ht _ _ _ _ _ h).1,(ht _ _ _ _ _ h).2.1⟩
  · rintro ⟨y,p⟩ _
    rw [show 524288 * V^3 * H^3 * Q^2 * R = 524288 * V^2 * H^3 * (Q*V) * Q * R by ring]
    have hs' := hs.preimage (measurable_const (a := (y,p)) |>.prodMk measurable_id)
    refine exterior_slice hV hQ hR (by positivity) hH (by positivity) (-spin y p) hs' ?_ ?_
    · rintro o ⟨x,z⟩ h
      exact (ht y p o x z h).2.2.1
    · intro o
      exact binary_volume hE hr hM _ (hs'.preimage (measurable_const.prodMk measurable_id))
        (t y p o) (fun x z h => (ht y p o x z h).2.2.2)

end TruthMines.FiveBody
