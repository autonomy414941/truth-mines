/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CappedBundleWeight5
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public noncomputable section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Exact radial transport Carleman domination for actual curves in a
fixed positive real fibre metric. The proof is the boundary product
rule before integration and permits a merely C¹ capped rate. -/
theorem radial_transport_energy_of_nonincreasing_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a≤b) (v dv : ℝ→E) (lam dlam : ℝ→ℝ)
    (hv : Continuous v) (hdv : Continuous dv)
    (hl : Continuous lam) (hdl : Continuous dlam)
    (hvd : ∀ t∈Icc a b,HasDerivAt v (dv t) t)
    (hld : ∀ t∈Icc a b,HasDerivAt lam (dlam t) t)
    (hle : ∀ t∈Icc a b,dlam t≤0)
    (ha : v a=0) (hb : v b=0) :
    (∫ t in a..b,(lam t)^2*‖v t‖^2)≤
      ∫ t in a..b,‖dv t+lam t • v t‖^2 := by
  let F := fun t => lam t*⟪v t,v t⟫_ℝ
  let dF := fun t => dlam t*⟪v t,v t⟫_ℝ+2*lam t*⟪v t,dv t⟫_ℝ
  have hdF : ∀ t∈Icc a b,HasDerivAt F (dF t) t := by
    intro t ht
    have h := (hld t ht).mul ((hvd t ht).inner ℝ (hvd t ht))
    convert h using 1
    dsimp [dF]
    rw [real_inner_comm (dv t) (v t)]
    ring
  have hc : Continuous dF := by
    unfold dF
    fun_prop
  have hD : ∀ t∈uIcc a b,HasDerivAt F (dF t) t := by rwa [uIcc_of_le hab]
  have hint := integral_eq_sub_of_hasDerivAt hD (hc.intervalIntegrable _ _)
  have hdiv : (∫ t in a..b,dF t)=0 := by
    simpa [F,ha,hb] using hint
  let L := fun t => (lam t)^2*‖v t‖^2
  let R := fun t => ‖dv t+lam t • v t‖^2
  have hL : Continuous L := by unfold L; fun_prop
  have hR : Continuous R := by unfold R; fun_prop
  have hp (t : ℝ) (ht : t∈Icc a b) : L t≤R t-dF t := by
    dsimp [L,R,dF]
    rw [←real_inner_self_eq_norm_sq (v t),←real_inner_self_eq_norm_sq (dv t+lam t • v t)]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm (dv t) (v t)]
    have huv : 0≤⟪dv t,dv t⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; positivity
    have hu : 0≤⟪v t,v t⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; positivity
    nlinarith only [huv,mul_nonpos_of_nonpos_of_nonneg (hle t ht) hu]
  have hm := integral_mono_on (μ:=volume) hab (hL.intervalIntegrable _ _) ((hR.sub hc).intervalIntegrable _ _) hp
  change (∫ t in a..b,L t)≤∫ t in a..b,R t-dF t at hm
  rw [integral_sub (μ:=volume) (hR.intervalIntegrable _ _) (hc.intervalIntegrable _ _),hdiv,sub_zero] at hm
  exact hm

/-- The capped logarithmic radial weight satisfies the above domination
for any smooth compactly supported radial profile, independently of
its angular point or fibre component. -/
theorem capped_bundle_radial_transport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b δ η τ : ℝ} (hab : a≤b) (hδ : 0≤δ) (hτ : 0<τ)
    (v dv : ℝ→E) (hv : Continuous v) (hdv : Continuous dv)
    (hd : ∀ t∈Icc a b,HasDerivAt v (dv t) t)
    (ha : v a=0) (hb : v b=0) :
    (∫ t in a..b,(cappedLambda5 δ η τ t)^2*‖v t‖^2)≤
      ∫ t in a..b,‖dv t+cappedLambda5 δ η τ t • v t‖^2 := by
  let f := cappedLambda5 δ η τ
  let df := fun t => -δ*capSlope5 (t-capLogRadius5 η τ)*f t
  have hdf : Continuous df :=
    (continuous_const.mul (continuous_capSlope5.comp (continuous_id.sub continuous_const))).mul
      (continuous_cappedLambda5 δ η τ)
  refine radial_transport_energy_of_nonincreasing_rate hab v dv f df hv hdv
    (continuous_cappedLambda5 δ η τ) hdf hd (fun t _ => cappedLambda5_deriv δ η τ t) ?_ ha hb
  intro t _
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (capSlope5_nonneg _))
    (cappedLambda5_pos hτ δ η t).le

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
