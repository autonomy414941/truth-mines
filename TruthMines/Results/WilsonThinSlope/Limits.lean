module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.StateLimits


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def interior (k : X) : Parameters :=
  (flatG (direction k), blend ‖k‖ (flatCov (direction k)) (gLimit • eye))

lemma state_inner {k : X} (h0 : k ≠ 0) :
    Tendsto (fun n => state n (shrink n k)) atTop (𝓝 (interior k)) := by
  obtain ⟨C,_,H⟩ := central_bounds
  obtain ⟨D,_,J⟩ := low_control
  have hs : Tendsto (fun n => gradient (shrink n k)) atTop (𝓝 (flatG (direction k))) := by
    apply smoothed_limit (C := C) (k := k)
    filter_upwards [shrink_admissible k, eventually_ge_atTop 2] with n hk hn
    have h := (H n hn _ hk (shrink_ne hn h0)).2.2.2.2.2
    rwa [shrink_direction hn] at h
  have hl : Tendsto (fun n => low n (shrink n k)) atTop (𝓝 (flatCov (direction k))) := by
    apply smoothed_limit (C := D) (k := k)
    filter_upwards [shrink_admissible k, eventually_ge_atTop 2] with n hk hn
    have h := J n hn _ hk (shrink_ne hn h0)
    rwa [shrink_direction hn] at h
  have hh := high_limit (k := fun n => shrink n k) (shrink_admissible k)
  have hx := (hl.const_smul (mix ‖k‖)).add (hh.const_smul (1-mix ‖k‖))
  refine (hs.prodMk_nhds hx).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [state,cov,unshrink_norm hn,blend]

lemma bulk_inner {k : X} (h0 : k ≠ 0) :
    Tendsto (fun n => ‖shrink n k‖^4 * bulk (shrink n k)) atTop (𝓝 (lead (direction k))) := by
  obtain ⟨C,_,H⟩ := bulk_uniform
  apply smoothed_limit (C := C) (k := k)
  filter_upwards [shrink_admissible k,eventually_ge_atTop 2] with n hk hn
  have h := H _ hk (shrink_ne hn h0)
  rwa [shrink_direction hn, ← Real.norm_eq_abs] at h

lemma rem_inner {k : X} (h0 : k ≠ 0) :
    Converges fun n => ‖shrink n k‖^4 * remainder n (shrink n k) := by
  have hs := shrink_admissible k
  have hz : ∀ᶠ n in atTop, shrink n k ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn using shrink_ne hn h0
  have ht := coeff_limit hs hz (state_inner h0)
  by_cases h : 1 < ‖k‖
  · refine ⟨_, ((bulk_inner h0).sub_const (lead (direction k)) |>.add
      (ht.sub_const (extra (direction k)))).congr' ?_⟩
    filter_upwards [shrink_small k, hz, eventually_ge_atTop 2] with n hk hne hn
    have hi : shrink n k ∈ middle n := (middle_iff hn _).mpr
      ⟨by rwa [unshrink_norm hn],hk⟩
    rw [point_in hne hi, shrink_direction hn]
  · refine ⟨_, ((bulk_inner h0).add ht).congr' ?_⟩
    filter_upwards [hs, eventually_ge_atTop 2] with n hk hn
    have ho : shrink n k ∉ middle n := fun hi =>
      h (by simpa only [unshrink_norm hn] using ((middle_iff hn _).mp hi).1)
    rw [remainder,indicator_of_mem hk,indicator_of_notMem ho,sub_zero,mul_add]

lemma rem_outer {k : X} (h0 : k ≠ 0) :
    Converges fun n => ‖k‖^4 * remainder n k := by
  by_cases hk : k ∈ zone
  · have hs : Tendsto (fun n => state n k) atTop (𝓝 (gradient k,gLimit • eye)) :=
      tendsto_const_nhds.prodMk_nhds (cov_outer hk h0)
    have ht := coeff_limit (k := fun _ => k) (Eventually.of_forall fun _ => hk)
      (Eventually.of_forall fun _ => h0) hs
    refine ⟨_, ((ht.const_add (‖k‖^4 * bulk k)).sub_const
      (‖k‖^4 * if ‖k‖ ≤ 1 then intermediate k else 0)).congr' ?_⟩
    have hw := width_lim.atTop_mul_const (norm_pos_iff.mpr h0)
    filter_upwards [hw.eventually (eventually_gt_atTop 1), eventually_ge_atTop 2]
      with n ha hn
    simp only [remainder,indicator, middle_iff hn, and_iff_right ha,
      hk, ite_true, mul_sub,mul_add]
  refine ⟨0,tendsto_const_nhds.congr' ?_⟩
  exact Eventually.of_forall fun n => by simp [remainder,hk]

lemma two_scales : TwoScales remainder :=
  ⟨fun n _ => remainder_meas n,remainder_bound,fun _ => rem_outer,fun _ => rem_inner⟩

end

end TruthMines.Results.WilsonThinSlope
