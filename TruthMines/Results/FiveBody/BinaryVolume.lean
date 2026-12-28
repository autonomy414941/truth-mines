module

public import TruthMines.Results.FiveBody.EnergySlice
public import TruthMines.Results.FiveBody.Projection

/-!
# Tight binary volume near a collision

The squared momentum is restricted to a window whose center may depend on the
position and may diverge at zero separation. A second bound applies to the spin
component parallel to the direction of a third particle.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace Real

abbrev PairPhase := Space × Space

private lemma weighted_window (f : Space → Space) (hc : Continuous f)
    (hu : ∀ x, ‖f x‖ ≤ ‖x‖) {H R B : ℝ} (hH : 0 ≤ H) (hR : 0 < R) (hB : 0 ≤ B)
    (htube : ∀ r : ℝ, 0 ≤ r →
      volume {x | ‖x‖ ≤ R ∧ ‖f x‖ ≤ r} ≤ ENNReal.ofReal (8*R*r^2))
    (s : Set PairPhase) (hs : MeasurableSet s) (t : Space → ℝ)
    (h : ∀ x p, (x,p) ∈ s → ‖x‖ ≤ R ∧ |⟪f x,p⟫| ≤ B ∧
        t x ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t x + H) :
    volume s ≤ ENNReal.ofReal (64 * B * H * π * R^2) := by
  rw [show 64*B*H*π*R^2 = (32*B*H*π*R)*R*2 by ring]
  apply measure_dyadic (fun a => ‖f a.1‖) hR (by positivity)
  · rintro ⟨x,p⟩ hxp
    exact ⟨norm_nonneg _, (hu x).trans (h x p hxp).1⟩
  · have hn := htube 0 le_rfl
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, ENNReal.ofReal_zero,
      nonpos_iff_eq_zero] at hn
    exact zero_product hn (fun x p hh => ⟨(h x p hh.1).1,hh.2.le⟩)
  · intro r hr _
    let u := {x : Space | ‖x‖ ≤ R ∧ r/2 < ‖f x‖ ∧ ‖f x‖ ≤ r}
    have hm : MeasurableSet u := (measurableSet_le continuous_norm.measurable
      measurable_const).inter ((measurableSet_lt measurable_const hc.norm.measurable).inter
      (measurableSet_le hc.norm.measurable measurable_const))
    have hv : volume u ≤ ENNReal.ofReal (8*R*r^2) :=
      (measure_mono (fun _ hx => ⟨hx.1, hx.2.2⟩ : u ⊆ {x | ‖x‖ ≤ R ∧ ‖f x‖ ≤ r})).trans (htube r hr.le)
    have hc' : Continuous (fun z : PairPhase => ‖f z.1‖) := hc.norm.comp continuous_fst
    rw [show 32*B*H*π*R*r = 8*R*r^2 * (2*(B/(r/2))*(H*π)) by field_simp; ring]
    refine slice_bound (hs.inter ((measurableSet_lt measurable_const hc'.measurable).inter
      (measurableSet_le hc'.measurable measurable_const))) hm (by positivity) (by positivity)
      hv (fun x p hh => ⟨(h x p hh.1).1, hh.2⟩) ?_
    intro x hx
    have hne := norm_pos_iff.mp (lt_trans (by positivity) hx.2.1)
    refine energy_slab (norm_normalize_eq_one_iff.mpr hne) (t x) hH (by positivity) _ ?_
    intro p hp
    obtain ⟨_,hb,h1,h2⟩ := h x p hp.1
    refine ⟨?_,h1,h2⟩
    rw [NormedSpace.normalize, real_inner_smul_left, inv_mul_eq_div, abs_div, abs_norm]
    gcongr
    exact hx.2.1.le

/-- Position cutoff R and product bound B on separation times momentum.
For R of order W⁻² and B of order W⁻¹ the bound is of order W⁻⁵. -/
theorem binary_volume {H R B : ℝ} (hH : 0 ≤ H) (hR : 0 < R) (hB : 0 ≤ B)
    (s : Set PairPhase) (hs : MeasurableSet s) (t : Space → ℝ)
    (h : ∀ x p, (x,p) ∈ s → ‖x‖ ≤ R ∧ ‖x‖*‖p‖ ≤ B ∧
        t x ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t x + H) :
    volume s ≤ ENNReal.ofReal (64 * B * H * π * R^2) := by
  refine weighted_window id continuous_id (fun _ => le_rfl) hH hR hB ?_ s hs t ?_
  · intro r hr
    rcases le_total r R with hrR|hRr
    · refine (volume_bounded hr _ (fun x hx => hx.2)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show 8*r^3 = 8*r*r^2 by ring]
      gcongr
    · refine (volume_bounded hR.le _ (fun x hx => hx.1)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show 8*R^3 = 8*R*R^2 by ring]
      gcongr
  · intro x p hh
    obtain ⟨hx,hp,he⟩ := h x p hh
    exact ⟨hx,by simpa [Real.norm_eq_abs] using
      (norm_inner_le_norm (𝕜 := ℝ) x p).trans hp, he⟩

/-- If the binary spin projected onto a unit axis is at most B, one can use
this B in place of the full product of radius and momentum. -/
theorem binary_projected_volume {e : Space} (he : ‖e‖ = 1) {H R B : ℝ}
    (hH : 0 ≤ H) (hR : 0 < R) (hB : 0 ≤ B)
    (s : Set PairPhase) (hs : MeasurableSet s) (t : Space → ℝ)
    (h : ∀ x p, (x,p) ∈ s → ‖x‖ ≤ R ∧ |⟪e,spin x p⟫| ≤ B ∧
        t x ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t x + H) :
    volume s ≤ ENNReal.ofReal (64 * B * H * π * R^2) := by
  refine weighted_window (spin e) (continuous_spin_const e)
    (fun x => by simpa [he] using norm_spin_le e x) hH hR hB ?_ s hs t ?_
  · intro r hr
    have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    rw [show 8*R*r^2 = 8*r*r*R by ring]
    simpa [he] using volume_spin_tube he0 0 hR.le hr
      {x | ‖x‖ ≤ R ∧ ‖spin e x‖ ≤ r}
      (fun p hp => ⟨hp.1, by simpa using hp.2⟩)
  · intro x p hh
    rw [spin_inner_rotate]
    exact h x p hh

end TruthMines.FiveBody
