module

public import TruthMines.Results.FiveBody.VisitRegion

/-!
# The angular change over an entire isolated visit
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

variable {X : System} {m : Masses} {t : ℝ}

variable {q a b s : ℝ}

theorem Isolated.torque (h : X.Isolated m q t) (hn : X.Newton m t) :
    ∃ r, HasDerivAt (X.rotation m) r t ∧ ‖r‖ ≤ 88*m.outer.total/q^3 := by
  obtain ⟨r,hr,hb⟩ := cluster_torque (q := X.internal) (u := X.internalVelocity)
    (Q := X.externalPair t) (b := (X.cluster m).q) (v := (X.cluster m).u t)
    m.internal_pos m.outside_pos h.positive h.far h.close hn.velocities hn.accelerations
    hn.cluster (m.internal_moment _) (m.internal_moment _) m.internal_total
  refine ⟨r,?_,hb.trans ?_⟩
  · rw [show X.rotation m = fun s =>
        clusterSpin m.internal (X.internal s) (X.internalVelocity s) ((X.cluster m).q s)
      from funext (X.rotation_identity m)]
    exact hr
  · rw [m.outside_sum,← X.size_identity]
    have hq := h.positive
    have hm := m.outer.total_pos
    exact (mul_le_mul_of_nonneg_left (size_bound h.size) (by positivity)).trans_eq (by ring)

lemma visit_torque (hn : ∀ t ∈ Icc a b, X.Newton m t)
    (hi : ∀ t ∈ Icc a b, X.Isolated m q t) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ‖X.rotation m t - X.rotation m s‖ ≤ (b-a)*(88*m.outer.total/q^3) := by
  have hh {r v : ℝ} (hr : r ∈ Icc a b) (hv : v ∈ Icc a b) (h : r ≤ v) :
      ‖X.rotation m v-X.rotation m r‖ ≤ (b-a)*(88*m.outer.total/q^3) := by
    have hsub : Icc r v ⊆ Icc a b := Icc_subset_Icc hr.1 hv.2
    have hq := (hi t ht).positive
    have hm := m.outer.total_pos
    exact (change_le_const h fun w hw => (hi w (hsub hw)).torque (hn w (hsub hw))).trans
      (mul_le_mul_of_nonneg_right (by linarith [hr.1,hv.2]) (by positivity))
  rcases le_total s t with h|h
  · exact hh hs ht h
  · rw [norm_sub_rev]
    exact hh ht hs h

lemma Newton.size_deriv (h : X.Newton m t) (hx : X.x.q t ≠ 0) :
    HasDerivAt (X.size m) (X.rate m t) t := by
  have he : HasDerivAt (X.sizeSq m) (2*X.contraction m t) t := by
    have hd := ((HasDerivAt.norm_sq h.inner).const_mul m.pair.μ).add
      ((HasDerivAt.norm_sq h.relative).const_mul m.triple.μ)
    convert hd using 1
    · rfl
    rw [contraction,innerMomentum,momentum,real_inner_smul_right,real_inner_smul_right]
    ring
  have hp := (size_pos (m := m) hx).ne'
  have hn : X.sizeSq m t ≠ 0 := by rw [← square_size]; exact pow_ne_zero _ hp
  convert he.sqrt hn using 1
  · rfl
  change X.contraction m t / X.size m t = 2*X.contraction m t / (2*X.size m t)
  field_simp

lemma Newton.contraction_cont (h : X.Newton m t) : ContinuousAt (X.contraction m) t :=
  (h.inner.continuous.inner (𝕜 := ℝ) (h.inner_accel.continuous.const_smul m.pair.μ)).add
    (h.relative.continuous.inner (𝕜 := ℝ)
      ((h.u₃.sub h.binary_accel).continuous.const_smul m.triple.μ))

lemma Newton.rate_cont (h : X.Newton m t) (hx : X.x.q t ≠ 0) :
    ContinuousAt (X.rate m) t :=
  h.contraction_cont.div (h.size_deriv hx).continuousAt (size_pos hx).ne'

end System
end TruthMines.FiveBody
