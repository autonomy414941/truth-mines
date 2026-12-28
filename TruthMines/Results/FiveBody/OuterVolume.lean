module

public import TruthMines.Results.FiveBody.Projection

/-!
# Two exterior Jacobi vectors and angular momentum

The first pair may have a separate restriction on its angular momentum.
The bound is uniform in the offset, which may contain the spin of a triple.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace

abbrev Exterior := Space × ((Space × Space) × Space)

private lemma outer_slice {V H B Q : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hQ : 0 < Q) (a : Space) {y : Space} (hy : y ≠ 0)
    (s : Set ((Space × Space) × Space)) (hs : MeasurableSet s)
    (ht : ∀ x p z, ((x,p),z) ∈ s → ‖x‖ ≤ Q ∧ ‖p‖ ≤ V ∧ ‖z‖ ≤ V ∧
      ‖spin x p‖ ≤ B ∧ ‖spin x p + spin y z - a‖ ≤ H) :
    volume s ≤ ENNReal.ofReal ((1024*V*H*B*Q) * (8*(H/‖y‖)*(H/‖y‖)*V)) := by
  let e := normalize y
  have he : ‖e‖ = 1 := norm_normalize_eq_one_iff.mpr hy
  let t := {u : Space × Space | ‖u.1‖ ≤ Q ∧ ‖u.2‖ ≤ V ∧
    |⟪e,spin u.1 u.2⟫ - ⟪e,a⟫| ≤ H ∧ ‖spin u.1 u.2‖ ≤ B}
  have hm : MeasurableSet t := by
    have hctr : Continuous (fun u : Space × Space => |⟪e,spin u.1 u.2⟫ - ⟪e,a⟫|) :=
      ((continuous_const.inner continuous_spin).sub continuous_const).abs
    exact (measurableSet_le continuous_fst.norm.measurable measurable_const).inter
      ((measurableSet_le continuous_snd.norm.measurable measurable_const).inter
        ((measurableSet_le hctr.measurable measurable_const).inter
          (measurableSet_le continuous_spin.norm.measurable measurable_const)))
  refine slice_bound hs hm (by positivity) (by positivity)
    (projected_spin_volume he ⟪e,a⟫ hV hH hB hQ t hm (fun _ _ h => h)) ?_ ?_
  · rintro ⟨x,p⟩ z h
    obtain ⟨hx,hp,_,hb,htot⟩ := ht _ _ _ h
    refine ⟨hx,hp,?_,hb⟩
    have hu := (inner_bound he _).trans htot
    have hzero : ⟪e,spin y z⟫ = 0 := by
      simp [e, NormedSpace.normalize, real_inner_smul_left]
    rwa [inner_sub_right, inner_add_right, hzero, add_zero] at hu
  · rintro ⟨x,p⟩ _
    refine volume_spin_tube hy (a - spin x p) hV hH _ ?_
    intro z h
    obtain ⟨_,_,hz,_,htot⟩ := ht x p z h
    exact ⟨hz, by rwa [show spin y z - (a - spin x p) = spin x p + spin y z - a by abel]⟩

/-- Volume for bounded positions and momenta with two angular restrictions.
In particular, setting the common position cutoff to V gives an upper bound
proportional to V⁴ B H³. -/
theorem exterior_spin_volume {V H B Q R : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hQ : 0 < Q) (hR : 0 < R) (a : Space) (s : Set Exterior) (hs : MeasurableSet s)
    (ht : ∀ y x p z, (y,(x,p),z) ∈ s → ‖y‖ ≤ R ∧ ‖x‖ ≤ Q ∧ ‖p‖ ≤ V ∧ ‖z‖ ≤ V ∧
      ‖spin x p‖ ≤ B ∧ ‖spin x p + spin y z - a‖ ≤ H) :
    volume s ≤ ENNReal.ofReal (524288 * V^2 * H^3 * B * Q * R) := by
  rw [show 524288*V^2*H^3*B*Q*R = 262144*V^2*H^3*B*Q*R*2 by ring]
  apply measure_dyadic (fun a => ‖a.1‖) hR (by positivity)
  · rintro ⟨y,⟨x,p⟩,z⟩ h
    exact ⟨norm_nonneg _, (ht _ _ _ _ h).1⟩
  · exact zero_product (measure_singleton (0 : Space))
      (fun y _ h => mem_singleton_iff.mpr (norm_eq_zero.mp h.2))
  · intro r hr _
    let t := {y : Space | r/2 < ‖y‖ ∧ ‖y‖ ≤ r}
    have hm : MeasurableSet t := (measurableSet_lt measurable_const
      continuous_norm.measurable).inter (measurableSet_le continuous_norm.measurable measurable_const)
    have hc : Continuous (fun a : Exterior => ‖a.1‖) := continuous_fst.norm
    rw [show 262144*V^2*H^3*B*Q*r =
        8*r^3 * ((1024*V*H*B*Q)*(8*(H/(r/2))*(H/(r/2))*V)) by field_simp; ring]
    have hm' : MeasurableSet {a ∈ s | r/2 < ‖a.1‖ ∧ ‖a.1‖ ≤ r} :=
      hs.inter ((measurableSet_lt measurable_const hc.measurable).inter
        (measurableSet_le hc.measurable measurable_const))
    refine slice_bound hm' hm (by positivity) (by positivity)
      (volume_bounded hr.le t (fun _ h => h.2)) (fun _ _ h => h.2) ?_
    intro y hy
    refine (outer_slice hV hH hB hQ a (norm_pos_iff.mp (lt_trans (by positivity) hy.1)) _
      (hm'.preimage (measurable_const.prodMk measurable_id))
      (fun x p z h => (ht y x p z h.1).2)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr <;> exact hy.1.le

end TruthMines.FiveBody
