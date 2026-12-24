module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Clutch

/-!
# Uniform control of the exterior coordinate and the divided normal
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

theorem small_product {r : ℂ} (hr : r ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hs : ‖r‖ < ε) :
    ∀ᶠ x : L × L in 𝓝 (ringPoint r,0),
      ∀ k, ev L k x.1 ≠ 0 ∧ ‖ev L k x.1‖ < ε ∧ ‖ev L k x.2‖ < ε := by
  have h₀ : ‖ringPoint r‖ < ε := by
    rw [ringPoint,norm_smul]
    have hv : ‖positiveCoord‖ ≤ 1 := by
      apply (p.norm_le zero_le_one).mpr
      intro z
      change ‖(left z).val‖ ≤ 1
      exact mem_closedBall_zero_iff.mp (left z).property
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg r) hv) hs
  have h₁ := (isOpen_lt (continuous_fst (X:=L) (Y:=L)).norm (continuous_const (y:=ε))).mem_nhds
    (x := (ringPoint r,(0:L))) h₀
  have h₂ := (isOpen_lt (continuous_snd (X:=L) (Y:=L)).norm (continuous_const (y:=ε))).mem_nhds
    (x := (ringPoint r,(0:L))) (by simpa using hε)
  have hn : 0 < ‖r‖ / 4 := by positivity
  have h₃ := (continuous_fst (X:=L) (Y:=L)).continuousAt (x:=(ringPoint r,(0:L)))
  filter_upwards [h₁,h₂,h₃.preimage_mem_nhds (ball_mem_nhds _ hn)] with x hx hy hz k
  refine ⟨?_,(x.1.val.norm_coe_le_norm k).trans_lt hx,(x.2.val.norm_coe_le_norm k).trans_lt hy⟩
  intro h
  have hdist : ‖x.1-ringPoint r‖ < ‖r‖/4 := mem_ball_iff_norm.mp hz
  have he : ‖ev L k (x.1-ringPoint r)‖ < ‖r‖/4 :=
    ((x.1-ringPoint r).val.norm_coe_le_norm k).trans_lt hdist
  rw [map_sub,h,zero_sub,norm_neg,ringPoint,map_smul,norm_smul] at he
  change ‖r‖ * ‖p k‖ < _ at he
  have hq : ‖q k‖ ≤ 1 := by exact mem_closedBall_zero_iff.mp (right k).property
  have hp : 1/4 ≤ ‖p k‖ := by
    have h' := mul_le_of_le_one_right (norm_nonneg (p k)) hq
    rw [← norm_mul,relation] at h'
    norm_num at h' ⊢
    exact h'
  nlinarith [norm_nonneg r]

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
