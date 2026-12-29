module

public import TruthMines.Results.FiveBody.TripleVolume
public import TruthMines.Results.FiveBody.OuterVolume

/-!
# Incoming 24-dimensional volume estimates

The exterior variables are integrated last. In the case of backward
aiming, the line in momentum space may depend on all exterior variables.
It must be common to the entire interior fiber.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real

set_option synthInstance.maxSize 512

abbrev Phase := Exterior × Interior

def outerSpin (o : Exterior) : Space :=
  spin o.2.1.1 o.2.1.2 + spin o.1 o.2.2

def outerWindow (V Q R B H : ℝ) (a : Space) (o : Exterior) : Prop :=
  ‖o.1‖ ≤ R ∧ ‖o.2.1.1‖ ≤ Q ∧ ‖o.2.1.2‖ ≤ V ∧ ‖o.2.2‖ ≤ V ∧
  ‖spin o.2.1.1 o.2.1.2‖ ≤ B ∧ ‖outerSpin o - a‖ ≤ H

lemma measurable_outer (V Q R B H : ℝ) (a : Space) :
    MeasurableSet {o | outerWindow V Q R B H a o} := by
  have hc : Continuous (outerSpin) :=
    (continuous_spin.comp continuous_snd.fst).add
      (continuous_spin.comp (continuous_fst.prodMk continuous_snd.snd))
  exact (measurableSet_le continuous_fst.norm.measurable measurable_const).inter
    ((measurableSet_le continuous_snd.fst.fst.norm.measurable measurable_const).inter
    ((measurableSet_le continuous_snd.fst.snd.norm.measurable measurable_const).inter
    ((measurableSet_le continuous_snd.snd.norm.measurable measurable_const).inter
    ((measurableSet_le (continuous_spin.comp continuous_snd.fst).norm.measurable
      measurable_const).inter (measurableSet_le (hc.sub continuous_const).norm.measurable
        measurable_const)))))

lemma spin_tolerance {o : Exterior} {y p x z : Space} {L H : ℝ}
    (htot : ‖outerSpin o + (spin x z + spin y p)‖ ≤ H)
    (hi : ‖spin x z + spin y p‖ ≤ L) : ‖outerSpin o - 0‖ ≤ H + L := by
  rw [sub_zero]
  simpa using (norm_sub_le (outerSpin o + (spin x z + spin y p)) (spin x z + spin y p)).trans
    (add_le_add htot hi)

lemma exterior_slice {V Q R B H G : ℝ} (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hG : 0 ≤ G) (a : Space)
    {A : Type*} [MeasureSpace A] [SFinite (volume : Measure A)]
    {s : Set (Exterior × A)} (hs : MeasurableSet s)
    (ho : ∀ o i, (o,i) ∈ s → outerWindow V Q R B H a o)
    (hi : ∀ o, volume (Prod.mk o ⁻¹' s) ≤ ENNReal.ofReal G) :
    volume s ≤ ENNReal.ofReal (524288 * V^2 * H^3 * B * Q * R * G) := by
  have hm := measurable_outer V Q R B H a
  exact slice_bound hs hm (by positivity) hG
    (exterior_spin_volume hV hH hB hQ hR a _ hm (fun _ _ _ _ h => h)) ho (fun o _ => hi o)

/-- This covers the exterior-distance slab, the bounded-speed unit slab
and the unit slab with small angular momentum of the two singles. -/
theorem incoming_volume {V Q R B H r M L E D U : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L) (hE : 0 ≤ E) (hD : 0 < D) (hU : 0 ≤ U)
    {s : Set Phase} (hs : MeasurableSet s)
    (t : Exterior → Space → Space → Space → ℝ)
    (ho : ∀ o i, (o,i) ∈ s → outerWindow V Q R B H 0 o)
    (hi : ∀ o y p x z, (o,(y,p),x,z) ∈ s → D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D ∧ ‖p‖ ≤ U ∧
      internalWindow r M L E (t o y p) y p x z) :
    volume s ≤ ENNReal.ofReal (524288 * V^2 * H^3 * B * Q * R *
      (256*D*U*(L+M)^2 * (64 * min M L * E * π * r^2))) := by
  exact exterior_slice hV hQ hR hB hH (by positivity) 0 hs ho fun o =>
    triple_volume hr hM hL hE hD hU _ (hs.preimage (measurable_const.prodMk measurable_id))
      (t o) (hi o)

/-- On the other part of the unit slab, restrict the messenger momentum
to a tube of radius J prescribed by the exterior variables. -/
theorem aimed_incoming_volume {V Q R H r M L E D U J : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hU : 0 < U) (hJ : 0 ≤ J) {s : Set Phase} (hs : MeasurableSet s)
    (t : Exterior → Space → Space → Space → ℝ)
    (ho : ∀ o i, (o,i) ∈ s → outerWindow V Q R (Q*V) H 0 o)
    (hi : ∀ o, ∃ e a : Space, ‖e‖ = 1 ∧ ∀ y p x z, (o,(y,p),x,z) ∈ s →
      y ≠ 0 ∧ ‖y‖ ≤ D ∧ U/2 ≤ ‖p‖ ∧ ‖p‖ ≤ U ∧ ‖spin e p - a‖ ≤ J ∧
      internalWindow r M L E (t o y p) y p x z) :
    volume s ≤ ENNReal.ofReal (524288 * V^3 * H^3 * Q^2 * R *
      (256*D*(L+M)^2*J^2/U * (64 * min M L * E * π * r^2))) := by
  rw [show 524288 * V^3 * H^3 * Q^2 * R = 524288 * V^2 * H^3 * (Q*V) * Q * R by ring]
  apply exterior_slice hV hQ hR (by positivity) hH (by positivity) 0 hs ho
  intro o
  obtain ⟨e,a,he,ha⟩ := hi o
  exact aimed_triple_volume he a hr hM hL hE hD hU hJ _
    (hs.preimage (measurable_const.prodMk measurable_id)) (t o) ha

end TruthMines.FiveBody
